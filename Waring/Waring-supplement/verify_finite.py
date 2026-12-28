#!/usr/bin/env python3
"""Section 2 of Powers of 3/2 and the ideal Waring problem.

Read the paper's TeX tables, check all interval implications, and verify
the initial exponents directly. The default recomputes the first 10 words.
--row i additionally computes one word independently of the saved logs.
The later rows require very substantial resources. See README.md.
"""
from pathlib import Path
import argparse
import re

PAPER = Path(__file__).with_name("Waring.tex")


def need(ok, why):
    if not ok:
        raise ArithmeticError(why)


def table():
    tex = PAPER.read_text(encoding="utf-8")
    def block(name):
        left, right = "% BEGIN " + name, "% END " + name
        need(tex.count(left) == tex.count(right) == 1, name)
        return tex.split(left)[1].split(right)[0]
    a = 2048
    parts = re.findall(r"\\mathtt\{(.*?)\}", block("DIGITS"))
    words = [v for p in parts for v in p.split(r"\,")]
    need(len(words) == 100, "first table")
    for v in words:
        need(re.fullmatch(r"[0-9A-F]{4}", v), v)
        b = min(7*a//6, 10**10)
        yield a, b, 16, int(v, 16)
        a = b+1
    need(a == 10**10+1, "first endpoint")
    for name, count in (("EXTENSION", 10), ("WINDOWS", 6)):
        rows = re.findall(r"(\d+)\s*&\s*\\mathtt\{([A-F0-9]{8})\}", block(name))
        need(len(rows) == count, name)
        for endpoint, v in rows:
            b = int(endpoint)*10**6
            yield a, b, 32, int(v, 16)
            a = b+1
    need(a == 329_000_000_001, "last endpoint")


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--row", type=int, help="recompute a row by modular powering")
    arg.add_argument("--large", action="store_true", help="allow a row past 41")
    args = arg.parse_args()
    if args.row is not None and not 1 <= args.row <= 116:
        arg.error("row must be between 1 and 116")
    if args.row and args.row > 41 and not args.large:
        arg.error("read the resource warning before selecting --large")
    need(3**41 < 2**65, "exponent comparison")
    for k in (6, 7):
        need((-3**k) % (1 << k) >= 3**k // (1 << k) + 1, k)
    for k in range(8, 2048):
        m = 1 << k
        x = 3**k
        r = x % m
        need(m * min(r, m-r) > x, k)
    rows = list(table())
    need(len(rows) == 116, "interval count")
    for i, (a, b, w, v) in enumerate(rows, 1):
        need(w <= a <= b and 65*b+41*w < 82*a, i)
        need(0 < v < (1 << w)-1, i)
        if i <= 10 or i == args.row:
            if i > 41:
                from gmpy2 import mpz, powmod
                value = powmod(mpz(3), b, mpz(1) << a) >> (a-w)
            else:
                value = pow(3, b, 1 << a) >> (a-w)
            need(value == v, ("word", i))
            print(f"Computed row {i}: {v:0{w//4}X}")
    print("Direct checks 6 to 2047 and the implications of all 116 rows passed.")
    print("Only rows listed above were recomputed. Remaining values use the paper's table.")


if __name__ == "__main__":
    main()
