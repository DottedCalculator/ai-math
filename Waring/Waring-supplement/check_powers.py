#!/usr/bin/env python3
"""Verify the 16-bit windows by constructing full powers of 3."""
from fractions import Fraction
import argparse
import csv
import sys


def bounds(x, terms=40):
    z = Fraction(x-1,x+1)
    lower = 2*sum(z**(2*j+1)/(2*j+1) for j in range(terms))
    return lower,lower+2*z**(2*terms+1)/((2*terms+1)*(1-z*z))


def py_power(a,b):
    x = 3**b
    return x.bit_length(),(x>>(a-16))&65535


def main():
    opt = argparse.ArgumentParser(description=__doc__)
    opt.add_argument("--gmp",action="store_true")
    opt.add_argument("--chunk",type=int,default=24)
    opt.add_argument("--library")
    opt.add_argument("--workdir")
    opt.add_argument("--start",type=int,default=1)
    opt.add_argument("--end",type=int)
    args = opt.parse_args()
    end = args.end or (100 if args.gmp else 25)
    if not 1 <= args.start <= end <= 100:
        opt.error("require 1 <= start <= end <= 100")
    if args.gmp:
        from segmented import Engine
        read = Engine(args.library,args.chunk,args.workdir).full_window
    else:
        read = py_power
    lo3,hi3 = bounds(3)
    lo2,hi2 = bounds(2)
    lo,hi = lo3/hi2,hi3/lo2
    a = 1<<11
    write = csv.writer(sys.stdout,lineterminator="\n")
    write.writerow(["index","start","end","bits","window","hex"])
    for j in range(1,end+1):
        b = min(7*a//6,10_000_000_000)
        if j>=args.start:
            n,z = read(a,b)
            if not (n-1 < lo*b <= hi*b < n):
                raise ArithmeticError(f"incorrect length at interval {j}")
            write.writerow([j,a,b,n,format(z,"016b"),format(z,"04X")])
            sys.stdout.flush()
            if z in (0,65535):
                raise ArithmeticError(f"constant word at {j}")
        a=b+1
    if end==100 and a!=10_000_000_001:
        raise ArithmeticError("final interval mismatch")


if __name__=="__main__":
    main()

