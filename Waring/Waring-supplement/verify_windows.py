#!/usr/bin/env python3
"""Independent, small checks for the six intervals following 100,800,000,000.

The words are numerical input. This program verifies the implications of the
recorded words and the consistency of the accompanying data. It never generates
a full power of 3 and cannot recover the words from the short checksums.
"""
import argparse
import csv
import json
import re
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
PREVIOUS = 100_800_000_000
BOUND = 329_000_000_000
MODULI = (1_000_000_007, 1_000_000_009, 998_244_353, 4_294_967_291)
ENDS = (
    103_680_000_000, 130_600_000_000, 164_500_000_000,
    207_360_000_000, 261_200_000_000, 329_000_000_000,
)
WINDOWS = tuple(zip((PREVIOUS + 1,) + tuple(b + 1 for b in ENDS[:-1]), ENDS))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def separate():
    # A failure for k in [a,b] would put 3^b at distance at most
    # 3^b / 2^k <= 3^b / 2^a from the multiple 2^k m 3^(b-k) of 2^a.
    # The following two integer checks make this less than 2^(a-32).
    require(3**41 < 2**65, "power comparison")
    for a, b in WINDOWS:
        require(32 < a <= b and b % 2 == 0 and
                65*b + 41*32 < 82*a, f"separation at {b}")
    require(len(WINDOWS) == 6 and ENDS[-1] == BOUND, "final interval")


def atanh_reciprocal(d, n=40):
    low = sum(F(1, (2*j+1)*d**(2*j+1)) for j in range(n))
    tail = F(1, (2*n+1)*d**(2*n-1)*(d**2-1))
    return low, low+tail


# log_2(3) = 1 + atanh(1/5)/atanh(1/3).
p, q = atanh_reciprocal(5)
r, s = atanh_reciprocal(3)
LO, HI = 1+p/s, 1+q/r


def as_object(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate field in report")
    return obj


def number(row, key):
    require(isinstance(row, dict) and type(row.get(key)) is int, f"bad integer {key}")
    return row[key]


def residues(row, key, exponent=None):
    v = row.get(key)
    require(type(v) is list and len(v) == len(MODULI), f"bad residue list {key}")
    for t, m in zip(v, MODULI):
        require(type(t) is int and 0 <= t < m, f"residue outside range {key}")
        if exponent is not None:
            require(t == pow(3, exponent, m), f"power checksum modulo {m}")


def verify_record(row, a, b):
    require((number(row, "start"), number(row, "end")) == (a, b), f"interval at {b}")
    word = row.get("hex32")
    require(type(word) is str and re.fullmatch(r"[A-F0-9]{8}", word)
            and 0 < int(word, 16) < 2**32-1, f"word at {b}")
    n = b // 2
    bits = number(row, "bits")
    require(bits-1 < n*LO < n*HI < bits, f"power length at {b}")
    residues(row, "residues", n)
    for rec, width in ((row, 6*2**20), (row.get("repeat"), 5*2**20)):
        require(type(rec) is dict and rec.get("hex32") == word, f"repeat at {b}")
        h = 8*width
        j, offset = divmod(a, h)
        m = 1+(bits-1)//h
        require(number(rec, "chunk_bytes") == width and number(rec, "limbs") == m
                and number(rec, "word_offset") == offset
                and number(rec, "guard_bits") == offset-32
                and 2 <= j <= 2*m-2 and 128 <= offset < h
                and m.bit_length() < offset-32, f"diagonal geometry at {b}")
        residues(rec, "prev")
        residues(rec, "curr")
    return word


def records(folder):
    files = {path.name for path in folder.glob("w-*.json")}
    valid = {f"w-{b}.json" for b in ENDS}
    require(not files-valid, "unexpected report in folder")
    words = {}
    for a, b in WINDOWS:
        path = folder / f"w-{b}.json"
        if path.name in files:
            obj = json.loads(path.read_text(encoding="utf-8-sig"), object_pairs_hook=as_object)
            words[b] = verify_record(obj, a, b)
    return words


def compare_table(path, words):
    source = path.read_text(encoding="utf-8")
    require(source.count("% BEGIN WINDOWS") == source.count("% END WINDOWS") == 1,
            "missing table markers")
    body = source.split("% BEGIN WINDOWS")[1].split("% END WINDOWS")[0]
    cells = re.findall(r"([0-9,\\]+)\s*&\s*\\mathtt\{([A-F0-9]{8})\}", body)
    require("b/10^6" in source, "endpoint units")
    rows = [(int(b)*10**6, w) for b, w in cells]
    require(sorted(rows) == sorted(words.items()), "table and reports differ")
    require("65b+41" in source, "missing separation bound")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--reports", type=Path)
    ap.add_argument("--partial", action="store_true", help="check all available reports")
    ap.add_argument("--csv", action="store_true", help="print one record per interval")
    ap.add_argument("--paper", type=Path, help="also compare the typeset table")
    args = ap.parse_args()
    folder = args.reports or (HERE/"data"/"windows" if (HERE/"data"/"windows").is_dir()
                              else HERE/"results")
    require(folder.is_dir(), "report directory is missing")
    separate()
    words = records(folder)
    require(args.partial or len(words) == 6, f"{len(words)} reports available, expected 6")
    paper = args.paper or HERE/"Waring.tex"
    if args.paper or (not args.partial and paper.is_file()):
        compare_table(paper, words)
    through = PREVIOUS
    out = csv.writer(sys.stdout, lineterminator="\n")
    if args.csv:
        out.writerow(("start", "end", "hex32", "status", "contiguous_through"))
    for a, b in WINDOWS:
        if b in words and a == through+1:
            through = b
        if args.csv:
            out.writerow((a, b, words.get(b, ""), "checked" if b in words else "waiting", through))
        elif b in words:
            print(a, b, words[b])
    if not args.csv:
        print("3/4 separation checked on all 6 intervals.")
        print(f"{len(words)}/6 reports checked. Continuous coverage through {through}.")


if __name__ == "__main__":
    main()
