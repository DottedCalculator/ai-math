#!/usr/bin/env python3
"""Check extended blocks and optionally regenerate their 32-bit words.

Without --recompute or --python this checks TeX, endpoints, log and residue
metadata. Recomputing uses modular powering, separate from the saved full
powers and the carry-certified extraction.
"""
import argparse
import csv
import re
from pathlib import Path
from check_powers import bounds
from verify_blocks import require

BASE=Path(__file__).resolve().parent
MODS=(1000000007,1000000009,998244353,4294967291)


def printed():
    text=(BASE/"Waring.tex").read_text(encoding="utf8")
    body=text.split("% BEGIN EXTENSION")[1].split("% END EXTENSION")[0]
    require("65b+41w<82a" in text, "finite test in paper")
    pairs=re.findall(r"(\d+)\s*&\s*\\mathtt\{([A-F0-9]{8})\}",body)
    limit=int(re.search(r"\\newcommand\{\\finitebound\}\{([0-9\\,]+)\}",text)[1].replace(r"\,", ""))
    values=sorted((int(b)*10**6,h) for b,h in pairs)
    require(values and values[-1][0]==limit,"published endpoint")
    return values


def logs(data):
    a,b=bounds(3)
    c,d=bounds(2)
    rows={}
    for file in sorted([*data.glob("windows-*.csv"),*data.glob("squares-*.csv")]):
        with file.open(newline="",encoding="utf-8-sig") as f:
            for r in csv.DictReader(f):
                lo,hi=int(r["start"]),int(r["end"])
                diagonal="bits_in_root" in r
                exp=hi//2 if diagonal else hi
                n=int(r["bits_in_root"] if diagonal else r["bits"])
                require(n-1<a*exp/d<=b*exp/c<n,f"bit length at {exp}")
                if diagonal:
                    size=int(r["chunk_bytes"])*8
                    guard=int(r["guard_bits"])
                    digits=(n-1)//size+1
                    require(hi==2*exp and int(r["limbs"])==digits,"root shape")
                    require(lo%size==int(r["word_offset"])==guard+32 and guard>64,"word location")
                    require(digits<2**64 and 0<lo//size<2*digits,"diagonal indices")
                    for t in MODS:
                        for name in ("prev","curr"):
                            require(0<=int(r[name+"_mod"+str(t)])<t,"diagonal residue")
                for t in MODS:
                    key=("root_mod" if diagonal else "mod")+str(t)
                    require(int(r[key])==pow(3,exp,t),f"checksum {exp}, {t}")
                key=(lo,r["hex32"])
                require(rows.setdefault(hi,key)==key,f"different words at {hi}")
    return rows


def repeats(data):
    a,b=bounds(3)
    c,d=bounds(2)
    rows={}
    for file in sorted(data.glob("repeat-*.csv")):
        with file.open(newline="",encoding="utf-8-sig") as f:
            for r in csv.DictReader(f):
                lo,hi=int(r["start"]),int(r["end"])
                exp=hi//2
                n=int(r["root_bits"])
                require(2*exp==hi and n-1<a*exp/d<=b*exp/c<n,"repeat bit length")
                require(r["source"] in ("saved","rebuilt"),"source of base")
                for t in (2147483647,1000003,1000033):
                    require(int(r["residue_"+str(t)])==pow(3,exp,t),"repeat checksum")
                h=int(r["radix_bits"])
                m=int(r["limbs"])
                g=int(r["guard_used"])
                j,off=divmod(lo,h)
                require(h>0 and h%8==0 and m==(n-1)//h+1 and 0<j<=2*m-1,"repeat shape")
                require(off==int(r["offset"])==g+32 and 128<=off<min(100000,128+8*j),"repeat offset")
                u,v=int(r["low_diagonal"]),int(r["lower_carry"])
                require(0<=min(u,v)<=max(u,v)<1<<off,"repeat limbs")
                w=(u+v)>>g
                require(w==((u+v+m)>>g) and int(r["hex32"],16)==w%2**32,"carry interval")
                key=(lo,r["hex32"])
                require(rows.setdefault(hi,key)==key,f"different repeats at {hi}")
    return rows


def main():
    opt=argparse.ArgumentParser(description=__doc__)
    opt.add_argument("--logs",type=Path,default=BASE/"data")
    opt.add_argument("--recompute",action="store_true",help="GMP modular powering, large computation")
    opt.add_argument("--library")
    opt.add_argument("--chunk",type=int,default=32)
    opt.add_argument("--workdir",type=Path)
    opt.add_argument("--python",action="store_true",help="pure Python pow with modulus, very slow")
    opt.add_argument("--start",type=int,default=1)
    opt.add_argument("--end",type=int)
    args=opt.parse_args()
    pairs=printed()
    last=args.end or len(pairs)
    require(1<=args.start<=last<=len(pairs),"range")
    if args.recompute or args.python:
        if args.python:
            compute=lambda a,b: pow(3,b,1<<a)>>(a-32)
        else:
            from segmented import Engine
            eng=Engine(args.library,args.chunk,args.workdir)
            compute=lambda a,b: eng.modular_window(a,b,32)
            for a,b in ((53,64),(83,98),(357,414),(1000,1090),(23456,26888)):
                require(compute(a,b)==pow(3,b,1<<a)>>(a-32),"GMP window test")
    else:
        rows=logs(args.logs)
        require(len(rows)==len(pairs),"log coverage")
        require(rows==repeats(args.logs),"independent word comparison")
    require(3**41<2**65,"power comparison")
    a=10**10+1
    for i,(b,hx) in enumerate(pairs,1):
        require(32<=a<=b and 65*b+41*32<82*a, f"gap test at {b}")
        require(0<int(hx,16)<2**32-1,"constant word")
        if args.start<=i<=last:
            if args.recompute or args.python:
                v=compute(a,b)
                require(f"{v:08X}"==hx,f"modular recomputation failed at {b}")
            else:
                require(rows.get(b)==(a,hx),f"table vs log at {b}")
            print(i,a,b,hx,flush=True)
        a=b+1
    print("Extended table passed.")


if __name__=="__main__":
    main()
