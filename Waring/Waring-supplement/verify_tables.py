#!/usr/bin/env python3
"""Check the hundred 16-bit entries against both saved runs and against TeX.

This fast comparison checks the logs. Run verify_blocks.py and check_powers.py
to regenerate the actual bits.
"""
from pathlib import Path
import argparse
import csv
import re
from check_powers import bounds
from verify_blocks import intervals, small_tests, require

BASE=Path(__file__).resolve().parent


def read(f):
    with f.open(newline="",encoding="utf-8-sig") as data:
        return list(csv.DictReader(data))


def printed():
    text=(BASE/"Waring.tex").read_text(encoding="utf8")
    section=text.split("% BEGIN DIGITS")[1].split("% END DIGITS")[0]
    return re.findall(r"\b[0-9A-F]{4}\b",section.replace(r"\,", " "))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs",type=Path,default=BASE/"data")
    parser.add_argument("--modular",type=Path)
    parser.add_argument("--powers",type=Path,nargs="+")
    x=parser.parse_args()
    data=x.logs
    modular=read(x.modular or data/"modular.csv")
    full=[v for f in x.powers or [data/"powers-01-79.csv",data/"powers-80-100.csv"] for v in read(f)]
    small_tests()
    words=printed()
    require(len(modular)==len(full)==len(words)==100,"table lengths")
    lo3,hi3=bounds(3)
    lo2,hi2=bounds(2)
    for j,((a,b),u,v,word) in enumerate(zip(intervals(),modular,full,words),1):
        require(0<int(word,16)<65535,f"constant word at {j}")
        for row in (u,v):
            require([int(row[c]) for c in ("index","start","end")]==[j,a,b],f"index {j}")
            require(row["hex"]==word,f"word {j}")
        z=int(word,16)
        require(int(u["decimal"])==z and v["window"]==f"{z:016b}",f"format {j}")
        n=int(v["bits"])
        require(n-1<lo3*b/hi2<=hi3*b/lo2<n,f"full power length {j}")
    print("Tests below 2048 and 100 paired 16-bit windows through 10^10 passed.")


if __name__=="__main__":
    main()

