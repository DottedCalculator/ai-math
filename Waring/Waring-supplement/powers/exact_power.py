#!/usr/bin/env python3
"""Parallel squaring in Z/(2^K+1) with natural number coefficients.

The source has at most N/2 base-2^h digits. K >= 2h + log2(N) + 1.
For omega=2^(2K/N), each nontrivial geometric sum in omega^j cancels
in pairs separated by N/2^(1+v2(j)). The inverse transform thus works
even for composite 2^K+1. All digit products after convolution are
between 0 and 2^K-1. No floating point arithmetic on the powers.
"""
import ctypes as ct
import ctypes.util
import os
import sys
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from check_results import LN2, LN3, PRIMES


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def bit_length(e):
    n = int(e * LN3[0] / LN2[1]) + 1
    require((n - 1) * LN2[1] <= e * LN3[0] and e * LN3[1] < n * LN2[0], 'log enclosure')
    return n


class Z(ct.Structure):
    _fields_ = [('alloc', ct.c_int), ('size', ct.c_int), ('digits', ct.c_void_p)]


class GMP:
    def __init__(self):
        name = ctypes.util.find_library('gmp')
        if not name and os.name == 'nt':
            name = r'C:\Program Files\Git\ucrt64\bin\libgmp-10.dll'
        lib = self.lib = ct.CDLL(name or 'libgmp.so.10')
        require(sys.byteorder == 'little' and ct.sizeof(ct.c_void_p) == 8
                and ct.c_int.in_dll(lib, '__gmp_bits_per_limb').value == 64,
                '64-bit little-endian GMP required')
        p, u, i, size = ct.POINTER(Z), ct.c_ulong, ct.c_int, ct.c_size_t
        def bind(name, args, result=None):
            fun = getattr(lib, '__gmpz_' + name)
            fun.argtypes, fun.restype = args, result
            setattr(self, name, fun)
        bind('init2',[p,u])
        bind('clear',[p])
        bind('cmp',[p,p],i)
        bind('set_ui',[p,u])
        bind('setbit',[p,u])
        bind('sizeinbase',[p,i],size)
        bind('add',[p,p,p])
        bind('sub',[p,p,p])
        bind('mul',[p,p,p])
        bind('mul_ui',[p,p,u])
        bind('ui_pow_ui',[p,u,u])
        bind('fdiv_q_2exp',[p,p,u])
        bind('fdiv_r_2exp',[p,p,u])
        bind('mul_2exp',[p,p,u])
        bind('fdiv_ui',[p,u],u)
        bind('set',[p,p])
        self.version = ct.c_char_p.in_dll(lib,'__gmp_version').value.decode('ascii')

    @contextmanager
    def cells(self, n, bits):
        require(0 < bits <= (1 << 31) and n > 0, 'GMP slot size')
        data = [Z() for _ in range(n)]
        count = 0
        try:
            for d in data:
                self.init2(d, bits)
                count += 1
            yield data
        finally:
            for j in range(count):
                self.clear(data[j])

    def bytesize(self, x):
        require(x.size >= 0, 'negative raw integer')
        return (self.sizeinbase(x, 2)+7)//8 if x.size else 0

    def get(self, x):
        return ct.string_at(x.digits, self.bytesize(x))

    def load(self, x, data):
        size = (len(data)+7)//8
        require(size <= x.alloc, 'raw digit does not fit')
        if size:
            ct.memset(x.digits + 8*(size-1), 0, 8)
            ct.memmove(x.digits, data, len(data))
            while size and ct.c_uint64.from_address(x.digits+8*(size-1)).value == 0:
                size -= 1
        x.size = size


def schedule(pool, count, workers, operation):
    """Drain the pool before releasing the shared backing storage."""
    workers = min(workers, count)
    def block(w):
        return operation(w, count*w//workers, count*(w+1)//workers)
    pending = []
    try:
        for w in range(workers):
            pending.append(pool.submit(block, w))
        return [f.result() for f in pending]
    finally:
        for f in pending:
            if not f.done():
                f.cancel()
        for f in pending:
            if not f.cancelled():
                f.exception()


def geometry(nbytes, force=None):
    N = 32
    while nbytes > N * (3 << 20):
        N *= 2
    if force is not None:
        N = force
    require(2 <= N <= 1 << 17 and not (N & (N-1)), 'transform length')
    h = 64 * ((2*nbytes + 8*N-1)//(8*N))
    unit = max(64, N//2)
    K = unit * ((2*h + N.bit_length() + unit-1)//unit)
    require(2*h + N.bit_length() <= K and 2*K % N == 0 and 2*K + 512 < 2**31,
            'transform width')
    require(nbytes*8 <= N*h//2, 'source width')
    return N, h, K


class Ring:
    def __init__(self, g, modulus, K):
        self.g, self.modulus, self.K = g, modulus, K
        g.set_ui(modulus, 1)
        g.setbit(modulus, K)

    def reduce_product(self, out, prod, hi):
        # prod <= 2^(2K), allowing the residue -1.
        g = self.g
        g.fdiv_r_2exp(out, prod, self.K)
        g.fdiv_q_2exp(hi, prod, self.K)
        g.sub(out, out, hi)
        if out.size < 0:
            g.add(out, out, self.modulus)

    def twiddle(self, out, x, e, hi):
        g, K, M = self.g, self.K, self.modulus
        e %= 2*K
        if e == 0:
            g.set(out, x)
            return
        sign = e >= K
        if sign:
            e -= K
        g.fdiv_q_2exp(hi, x, K-e)
        g.fdiv_r_2exp(out, x, K-e)
        g.mul_2exp(out, out, e)
        if sign:
            g.sub(out, hi, out)
        else:
            g.sub(out, out, hi)
        if out.size < 0:
            g.add(out, out, M)

    def butterfly(self, a, b, e, scratch, inverse):
        g, M = self.g, self.modulus
        x,y,t = scratch
        if inverse:
            self.twiddle(x, b, -e, t)
            g.sub(b, a, x)
            if b.size < 0:
                g.add(b, b, M)
            g.add(a, a, x)
        else:
            g.sub(y, a, b)
            if y.size < 0:
                g.add(y, y, M)
            g.add(a, a, b)
            self.twiddle(b, y, e, t)
        if g.cmp(a, M) >= 0:
            g.sub(a, a, M)

    def convolution(self, data, workers, pool, log, complete=True):
        # Forward decimation in frequency, inverse decimation in time.
        g,K = self.g,self.K
        N = len(data)
        levels = N.bit_length()-1
        workers = min(workers,N//2)
        with g.cells(3*workers,K+192) as temp:
            def run(inverse):
                for depth in (range(1,levels+1) if inverse else range(levels,0,-1)):
                    half = 1 << (depth-1)
                    scale = K//half
                    def frm(w, lo, stop):
                        buf = temp[3*w:3*w+3]
                        for i in range(lo,stop):
                            j = i % half
                            low = 2*i-j
                            self.butterfly(data[low], data[low+half], j*scale, buf, inverse)
                    schedule(pool,N//2,workers,frm)
                    if depth in (levels,1) or depth % 4 == 0:
                        log(('inverse' if inverse else 'forward') + ' width ' + str(2*half))
            run(False)
            def squares(w,lo,stop):
                prod,hi = temp[3*w:3*w+2]
                for i in range(lo,stop):
                    x = data[i]
                    g.mul(prod,x,x)
                    self.reduce_product(x,prod,hi)
            schedule(pool,N,workers,squares)
            log('pointwise squares finished')
            run(True)
            def normalize(w,lo,stop):
                hi = temp[3*w]
                for i in range(lo,stop):
                    self.twiddle(data[i],data[i],-levels,hi)
            schedule(pool,N,workers,normalize)
            if complete:
                require(data[-1].size == 0, 'nonzero coefficient beyond the support')


def verify_file(g, path, exp, workers, pool):
    bits, n = bit_length(exp), path.stat().st_size
    require(n==(bits+7)//8, 'invalid file length for %d'%exp)
    with path.open('rb') as f:
        f.seek(n-1)
        require(8*(n-1)+f.read(1)[0].bit_length()==bits, 'invalid bit length')
    step = min(8 << 20, n)
    def check(w, lo, stop):
        residues = [0]*len(PRIMES)
        with path.open('rb',buffering=0) as f, g.cells(1,step*8+128) as (x,):
            f.seek(lo*step)
            for i in range(lo,stop):
                data = f.read(min(n-i*step,step))
                require(len(data)==min(n-i*step,step),'short read in modular check')
                g.load(x,data)
                for j,p in enumerate(PRIMES):
                    residues[j]=(residues[j] + g.fdiv_ui(x,p)*pow(2,8*i*step,p))%p
        return residues
    checks = schedule(pool,(n+step-1)//step,workers,check)
    residues = [sum(c)%p for c,p in zip(zip(*checks),PRIMES)]
    require(residues==[pow(3,exp,p) for p in PRIMES],'modular check failed for %d'%exp)
    return bits,residues


def power_seed(g, dest, e):
    require(0 < e <= (1 << 27), 'oversized GMP seed')
    with g.cells(1,2*e+128) as (x,), dest.open('xb') as f:
        g.ui_pow_ui(x,3,e)
        val = g.get(x)
        require(f.write(val)==len(val),'short seed write')
        f.flush()
        os.fsync(f.fileno())


def step(g, src, dest, factor, workers, pool, log=print, force=None):
    """Produce factor * src^2 using bounded GMP cells. Verify separately."""
    require(factor in (1,3) and 1 <= workers <= 96,'invalid square parameters')
    size = src.stat().st_size
    N,h,K = geometry(size,force)
    L = h//8
    m = (size+L-1)//L
    require(1 <= m <= N//2,'invalid source')
    log('transform N=%d h=%d K=%d, %d bytes'%(N,h,K,size))
    with g.cells(N,K+192) as data, g.cells(1,K+192) as (mod,):
        ring = Ring(g,mod,K)
        def load(w, lo, stop):
            with src.open('rb',buffering=0) as f:
                f.seek(lo*L)
                for i in range(lo,stop):
                    z = f.read(min(L,size-i*L))
                    require(len(z)==min(L,size-i*L),'short transform input')
                    g.load(data[i],z)
        schedule(pool,m,workers,load)
        ring.convolution(data,workers,pool,log)
        log('checking coefficients and propagating carries')
        with dest.open('xb') as out, g.cells(3,K+256) as (r,t,y):
            end = 0
            for i,x in enumerate(data):
                terms = max(0,min(i+1,2*m-1-i,m))
                if x.size:
                    require(terms>0 and x.size>0,'coefficient outside the support')
                    g.fdiv_q_2exp(t,x,2*h)
                    require(t.size == 0 or (t.size == 1 and
                            ct.c_uint64.from_address(t.digits).value < terms),
                            'coefficient exceeds convolution bound')
                if factor==3:
                    g.mul_ui(x,x,3)
                g.add(r,r,x)
                g.fdiv_r_2exp(y,r,h)
                g.fdiv_q_2exp(r,r,h)
                if y.size:
                    end = i*L+g.bytesize(y)
                length = max(0, L-8*y.size)
                if length:
                    ct.memset(y.digits+y.size*8,0,length)
                require(out.write((ct.c_ubyte*L).from_address(y.digits))==L,'short digit write')
            if r.size:
                extra = g.get(r)
                require(out.write(extra)==len(extra),'short final carry')
                end = N*L + len(extra)
            require(end>0,'zero result')
            out.truncate(end)
            out.flush()
            os.fsync(out.fileno())
        log('wrote %d bytes'%end)
