#!/usr/bin/env python3
"""Exact tests for the finite range. Python 3.10+. Use --gmp for long runs."""
import argparse
import csv
import sys

FIRST = 2048
LIMIT = 10**10
WIDTH = 16


def require(value, msg):
    if not value:
        raise ArithmeticError(msg)


def intervals():
    require(3**41 < 2**65, "power comparison")
    a = FIRST
    rows = []
    while a <= LIMIT:
        b = min(a + a//6, LIMIT)
        require(65*b+41*WIDTH < 82*a and a >= WIDTH, "incorrect interval")
        rows.append((a,b))
        a = b+1
    require(len(rows) == 100 and a == LIMIT+1, "wrong endpoint")
    return rows


def small_tests():
    for k in range(8,FIRST):
        r = pow(3,k,1<<k)
        require((min(r, (1<<k)-r)<<k)>3**k, f"distance test at {k}")
    require((-3**7)%(1<<7)==117 and (-3**6)%(1<<6)==39,"two remaining exponents")


def window(a,b):
    return pow(3,b,1<<a) >> (a-WIDTH)


def main():
    opt = argparse.ArgumentParser(description=__doc__)
    opt.add_argument("--start",type=int,default=1)
    opt.add_argument("--end",type=int)
    opt.add_argument("--gmp",action="store_true",help="use GMP, with bounded memory for large powers")
    opt.add_argument("--library",help="path to GMP")
    opt.add_argument("--chunk",type=int,default=24,help="working chunk size in MiB")
    opt.add_argument("--workdir",help="directory for temporary integer data")
    args = opt.parse_args()
    rows = intervals()
    small_tests()
    end = args.end or (100 if args.gmp else 25)
    if not (1 <= args.start <= end <= 100):
        opt.error("require 1 <= start <= end <= 100")
    if args.gmp:
        from segmented import Engine
        engine = Engine(args.library,args.chunk,args.workdir)
        read = engine.modular_window
        for a,b in [(20,31),(77,63),(93,120),(1000,1166),(11904,13888)]:
            require(window(a,b) == read(a,b), "modular test")
    else:
        read = window
    writer = csv.writer(sys.stdout,lineterminator="\n")
    writer.writerow(["index","start","end","hex","decimal"])
    for j in range(args.start,end+1):
        a,b = rows[j-1]
        z = read(a,b)
        writer.writerow([j,a,b,f"{z:04X}",z])
        sys.stdout.flush()
        require(0 < z < 65535, f"constant block at {j}")


if __name__ == "__main__":
    main()
