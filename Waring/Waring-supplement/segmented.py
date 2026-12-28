"""Bounded-memory integer arithmetic for the verification windows.

Nonnegative integers are stored in little-endian blocks on temporary files.
The arithmetic within one block uses GMP. All positions in the outer
convolution use Python integers, including on platforms where unsigned long
has 32 bits. No GMP function is passed a bit index exceeding 2^32-1.
"""
import ctypes as ct
import ctypes.util
from pathlib import Path
from tempfile import TemporaryDirectory
import contextlib


class Mpz(ct.Structure):
    _fields_ = [("alloc",ct.c_int),("size",ct.c_int),("ptr",ct.c_void_p)]


class Engine:
    def __init__(self, path=None, chunk_mib=24, workdir=None):
        libname = path or ct.util.find_library("gmp")
        if not libname:
            dll = Path(r"C:\Program Files\Git\ucrt64\bin\libgmp-10.dll")
            if dll.exists():
                libname = str(dll)
        if not libname:
            raise OSError("Use --library PATH for the GMP shared library.")
        if not 1 <= chunk_mib <= 96:
            raise ValueError("Choose a chunk size from 1 to 96 MiB.")
        self.lib = ct.CDLL(libname)
        p,ul,sz,i,v = ct.POINTER(Mpz),ct.c_ulong,ct.c_size_t,ct.c_int,ct.c_void_p

        def bind(name,args,result=None):
            f = getattr(self.lib,"__gmpz_"+name)
            f.argtypes,f.restype = args,result
            return f

        self.init = bind("init",[p])
        self.clear = bind("clear",[p])
        self.ui = bind("set_ui",[p,ul])
        self.read = bind("import",[p,sz,i,sz,i,sz,v])
        self.write = bind("export",[v,ct.POINTER(sz),i,sz,i,sz,p],v)
        self.add = bind("add",[p,p,p])
        self.mul = bind("mul",[p,p,p])
        self.mul_ui = bind("mul_ui",[p,p,ul])
        self.pow = bind("ui_pow_ui",[p,ul,ul])
        self.size = bind("sizeinbase",[p,i],sz)
        self.low = bind("fdiv_r_2exp",[p,p,ul])
        self.high = bind("fdiv_q_2exp",[p,p,ul])
        self.rem = bind("fdiv_ui",[p,ul],ul)
        self.C = chunk_mib << 20
        self.h = self.C*8
        self.workdir = workdir

    @contextlib.contextmanager
    def cells(self, n):
        a = [Mpz() for _ in range(n)]
        for x in a:
            self.init(x)
        try:
            yield a
        finally:
            for x in a:
                self.clear(x)

    def store_digit(self, f, x, buf, final=False):
        used = ct.c_size_t()
        if x.size and self.size(x,2)>self.h:
            raise ArithmeticError("output digit too large")
        self.write(buf,ct.byref(used),-1,1,0,0,x)
        if not final and used.value < self.C:
            ct.memset(ct.addressof(buf)+used.value,0,self.C-used.value)
        f.write(memoryview(buf)[:used.value if final else self.C])

    def load_digit(self, f, i, x, buf):
        f.seek(i*self.C)
        n = f.readinto(buf)
        if not n:
            raise ArithmeticError("short input")
        self.read(x,n,-1,1,0,0,buf)

    def square(self, src, dest, factor, buf, stop=None):
        """Emit factor*x^2. If stop is set, emit its low stop bits."""
        m = (src.stat().st_size+self.C-1)//self.C
        count = 2*m+1 if stop is None else min(2*m+1,(stop+self.h-1)//self.h)
        with self.cells(5) as (x,y,product,carry,digit), src.open("rb",buffering=0) as f, dest.open("wb") as out:
            end = 0
            for j in range(count):
                # Factors symmetric about the diagonal occur twice.
                for i in range(max(0,j-m+1),min(m-1,j//2)+1):
                    r = j-i
                    self.load_digit(f,i,x,buf)
                    if r == i:
                        self.mul(product,x,x)
                    else:
                        self.load_digit(f,r,y,buf)
                        self.mul(product,x,y)
                    scale = factor if r == i else 2*factor
                    if scale != 1:
                        self.mul_ui(product,product,scale)
                    self.add(carry,carry,product)
                width = self.h if stop is None else min(self.h,stop-j*self.h)
                self.low(digit,carry,width)
                self.high(carry,carry,self.h)
                if digit.size:
                    end = j*self.C+(self.size(digit,2)+7)//8
                self.store_digit(out,digit,buf,j+1==count)
            if carry.size and (stop is None or stop > count*self.h):
                raise ArithmeticError("unresolved final carry")
            out.truncate(max(1,end))

    def compute(self, b, a, full, width=16):
        if b < 0 or width not in (16,32) or not width <= a <= 2*b+width:
            raise ValueError("invalid exponent or bit window")
        with TemporaryDirectory(dir=self.workdir,prefix="waring-") as d:
            x,y = (Path(d)/name for name in ("x","y"))
            buf = ct.create_string_buffer(self.C)
            # The full run starts with an exact power. The modular run
            # works one binary digit at a time from the empty prefix.
            bits = bin(b)[2:]
            count = len(bits)
            while count and 2*int(bits[:count],2)+1>self.h:
                count -= 1
            with self.cells(1) as (prefix,), x.open("wb") as out:
                if full:
                    self.pow(prefix,3,int(bits[:count],2))
                else:
                    self.ui(prefix,1)
                    for bit in bits[:count]:
                        self.mul(prefix,prefix,prefix)
                        if bit=="1":
                            self.mul_ui(prefix,prefix,3)
                        if a < self.h:
                            self.low(prefix,prefix,a)
                self.store_digit(out,prefix,buf,True)
            for bit in bits[count:]:
                self.square(x,y,3 if bit=="1" else 1,buf,None if full else a)
                x.unlink()
                x,y = y,x
            with x.open("rb") as f:
                f.seek((a-width)//8)
                raw = int.from_bytes(f.read(1+width//8),"little")
                window = (raw >> ((a-width)%8)) & ((1<<width)-1)
                if not full:
                    return window
                f.seek(-1,2)
                bitcount = (x.stat().st_size-1)*8+int.from_bytes(f.read(1),"little").bit_length()
                f.seek(0)
                primes = (1_000_000_007,1_000_000_009)
                res = [0]*len(primes)
                offset = 0
                with self.cells(1) as (chunk,):
                    while (length:=f.readinto(buf)):
                        self.read(chunk,length,-1,1,0,0,buf)
                        for t,q in enumerate(primes):
                            res[t] = (res[t]+pow(2,offset,q)*self.rem(chunk,q))%q
                        offset += 8*length
            if res != [pow(3,b,q) for q in primes]:
                raise ArithmeticError("incorrect residues for full power")
            return bitcount,window

    def modular_window(self, a, b, width=16):
        return self.compute(b,a,False,width)

    def full_window(self, a, b, width=16):
        return self.compute(b,a,True,width)

