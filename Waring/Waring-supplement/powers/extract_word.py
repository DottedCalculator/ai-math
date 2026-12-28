#!/usr/bin/env python3
"""Certify a 32-bit word of the square of a little-endian root file.

For a = j*h+r, compute the exact convolution coefficients C[j-1] and
C[j] in radix B=2**h.  The omitted part of the integer quotient by B**j
is between 0 and m, where m is the number of input digits.  Refuse the
word if the endpoints can differ after shifting by r-32.
"""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import ctypes as ct
import ctypes.util
import os
from pathlib import Path

MODS = (1_000_000_007, 1_000_000_009, 998_244_353, 4_294_967_291)


class _Mpz(ct.Structure):
    _fields_ = [("alloc", ct.c_int), ("size", ct.c_int), ("data", ct.c_void_p)]


class _GMP:
    def __init__(self):
        name = os.environ.get("GMP_LIBRARY") or ct.util.find_library("gmp")
        if not name:
            name = (r"C:\Program Files\Git\ucrt64\bin\libgmp-10.dll"
                    if os.name == "nt" else "libgmp.so.10")
        # CDLL releases the GIL during the GMP calls. Each worker owns its
        # writable integers and buffers until the executor has shut down.
        self.lib = ct.CDLL(name)
        p, u, z, i = ct.POINTER(_Mpz), ct.c_ulong, ct.c_size_t, ct.c_int

        def bind(op, args, result=None):
            fn = getattr(self.lib, "__gmpz_" + op)
            fn.argtypes, fn.restype = args, result
            return fn

        self.init = bind("init", [p])
        self.clear = bind("clear", [p])
        self.load = bind("import", [p, z, i, z, i, z, ct.c_void_p])
        self.rem = bind("fdiv_ui", [p, u], u)
        self.mul = bind("mul", [p, p, p])
        self.add = bind("add", [p, p, p])
        self.addmul_ui = bind("addmul_ui", [p, p, u])
        self.add_ui = bind("add_ui", [p, p, u])
        self.shift = bind("fdiv_q_2exp", [p, p, u])
        self.cmp = bind("cmp", [p, p], i)
        self.get_ui = bind("get_ui", [p], u)

    @contextmanager
    def cells(self, n):
        values = []
        try:
            for _ in range(n):
                x = _Mpz()
                self.init(x)
                values.append(x)
            yield values
        finally:
            for x in values:
                self.clear(x)

    def residues(self, x):
        return tuple(self.rem(x, p) for p in MODS)


def _identity(st):
    return st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns


def extract(path, a, workers, chunk_bytes, log=print):
    """Return the word at bits [a-32,a) and both diagonal residue lists.

    The caller verifies the identity of the input power separately.
    Use a chunk size that leaves at least 32 bits in the target digit.
    """
    path = Path(path)
    if any(type(x) is not int for x in (a, workers, chunk_bytes)):
        raise TypeError("a, workers and chunk_bytes must be integers")
    if a < 32 or workers < 1 or not 5 <= chunk_bytes < 1 << 29:
        raise ValueError("invalid bit position, worker count or chunk size")
    ident = _identity(path.stat())
    size = ident[2]
    with path.open("rb", buffering=0) as f:
        if size == 0:
            raise ValueError("empty root file")
        f.seek(size - 1)
        if f.read(1) in (b"", b"\x00"):
            raise ValueError("missing or zero top byte")
    h = 8 * chunk_bytes
    m = (size + chunk_bytes - 1) // chunk_bytes
    j, r = divmod(a, h)
    if j >= 2 * m or r < 32:
        raise ValueError("change chunk size to keep the word in a square digit")
    if m > ct.c_ulong(-1).value:
        raise OverflowError("carry bound exceeds GMP unsigned long")
    first, stop = max(0, j - m), min(m, j // 2 + 1)
    count = stop - first
    threads = min(workers, count)
    if log is not None:
        log("extract a={} digits={} diagonals={},{} workers={}".format(
            a, m, j - 1, j, threads))
    g = _GMP()

    def worker(lo, hi, sums):
        checks = [[0] * len(MODS) for _ in range(2)]
        digits = {}
        terms = [0, 0]
        buf = ct.create_string_buffer(chunk_bytes)

        def read(f, idx, target):
            n = min(chunk_bytes, size - idx * chunk_bytes)
            if n <= 0 or f.readinto(buf) != n:
                raise ArithmeticError("short read of root digit {}".format(idx))
            g.load(target, n, -1, 1, 0, 0, buf)
            rr = g.residues(target)
            if digits.setdefault(idx, rr) != rr:
                raise ArithmeticError("inconsistent digit checksum")
            return rr

        with path.open("rb", buffering=0) as left, path.open("rb", buffering=0) as right, \
                g.cells(4) as (x, y, z, product):
            if any(_identity(os.fstat(f.fileno())) != ident for f in (left, right)):
                raise ArithmeticError("root file changed before extraction")
            left.seek(lo * chunk_bytes)
            saved, ry = None, None
            for i in range(lo, hi):
                rx = read(left, i, x)
                q = j - i
                # The current right index q is the preceding iteration's
                # index q-1. Only the first pair needs two right reads.
                if i < q < m and saved != q:
                    right.seek(q * chunk_bytes)
                    ry = read(right, q, y)
                rz = None
                if i < q - 1 < m:
                    right.seek((q - 1) * chunk_bytes)
                    rz = read(right, q - 1, z)
                for d, idx, other, rr in ((0, q - 1, z, rz), (1, q, y, ry)):
                    if idx < i or idx >= m:
                        continue
                    factor = 2
                    if idx == i:
                        other, rr, factor = x, rx, 1
                    g.mul(product, x, other)
                    g.addmul_ui(sums[d], product, factor)
                    terms[d] += factor
                    for t, p in enumerate(MODS):
                        checks[d][t] = (checks[d][t] + factor * rx[t] * rr[t]) % p
                y, z = z, y
                saved, ry = q - 1, rz
        for d in range(2):
            if tuple(checks[d]) != g.residues(sums[d]):
                raise ArithmeticError("partial diagonal checksum mismatch")
        return digits, checks, terms

    with g.cells(2 * threads + 4) as cells:
        prev, curr, lower, upper = cells[-4:]
        expected = [[0] * len(MODS) for _ in range(2)]
        totals = [0, 0]
        seen = {}
        with ThreadPoolExecutor(max_workers=threads) as pool:
            tasks = []
            for t in range(threads):
                lo = first + count * t // threads
                hi = first + count * (t + 1) // threads
                part = cells[2 * t:2 * t + 2]
                tasks.append((pool.submit(worker, lo, hi, part), part))
            for future, part in tasks:
                digits, checks, terms = future.result()
                for idx, rr in digits.items():
                    if seen.setdefault(idx, rr) != rr:
                        raise ArithmeticError("inconsistent worker digit checksums")
                for d, total in enumerate((prev, curr)):
                    g.add(total, total, part[d])
                    totals[d] += terms[d]
                    for t, p in enumerate(MODS):
                        expected[d][t] = (expected[d][t] + checks[d][t]) % p
        if _identity(path.stat()) != ident:
            raise ArithmeticError("root file changed during extraction")
        for d, coeff in enumerate((prev, curr)):
            k = j - 1 + d
            if totals[d] != max(0, min(k + 1, m, 2 * m - 1 - k)):
                raise ArithmeticError("incomplete convolution diagonal")
            if tuple(expected[d]) != g.residues(coeff):
                raise ArithmeticError("diagonal checksum mismatch")

        # C[t] <= m*(B-1)^2. For j>=2 the omitted part of x^2/B^j
        # is < m, so floor(C[j-1]/B) can increase by at most m.
        g.shift(lower, prev, h)
        g.add(lower, lower, curr)
        g.add_ui(upper, lower, m if j >= 2 else 0)
        g.shift(lower, lower, r - 32)
        g.shift(upper, upper, r - 32)
        if g.cmp(lower, upper):
            raise ArithmeticError("unresolved carry, try another chunk size")
        word = g.get_ui(lower) & 0xffffffff
    if word in (0, 0xffffffff):
        raise ArithmeticError("constant word requires further examination")
    return {"hex32": "{:08X}".format(word), "chunk_bytes": chunk_bytes,
            "limbs": m, "word_offset": r, "guard_bits": r - 32,
            "prev": expected[0], "curr": expected[1]}
