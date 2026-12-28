#!/usr/bin/env python3
"""Optional large computation for a single row of the last finite table.

Supply b, an existing scratch directory, and optionally a worker count.
Working files are private to this run and removed on normal exit. A
fresh computation of the power is compared with the recorded report.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import shutil
import sys
import tempfile

from exact_power import GMP, bit_length, verify_file, step, power_seed, require
from disk_square import diskstep
from extract_word import extract

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from verify_windows import WINDOWS, ENDS, verify_record, separate, as_object

GIB = 1 << 30

def compute(g, pool, tmp, threads, a, b, widths=(6<<20,5<<20), seed_limit=1<<27,
            ram_limit=255*GIB//100, log=print):
    chain = [b//2]
    while chain[-1] > seed_limit:
        chain.append(chain[-1]//2)
    prev = None
    for e in reversed(chain):
        size = (bit_length(e)+7)//8
        dest = tmp/f'power-{e}.bin'
        if prev is None:
            power_seed(g,dest,e)
        else:
            op = step if size <= ram_limit else diskstep
            op(g,prev,dest,3 if e % 2 else 1,threads,pool,log)
        bits,rr = verify_file(g,dest,e,threads,pool)
        log(f'Checked 3^{e} with {bits} bits')
        if prev is not None:
            prev.unlink()
        prev = dest
    first,second = [extract(prev,a,threads,w,log) for w in widths]
    require(first['hex32']==second['hex32'],'different words from the two radices')
    require(verify_file(g,prev,b//2,threads,pool)==(bits,rr),'power changed')
    return dict(first,start=a,end=b,bits=bits,residues=rr,repeat=second)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('end',type=int,choices=ENDS)
    ap.add_argument('scratch',type=Path)
    ap.add_argument('--workers',type=int,default=4,choices=range(1,9))
    args = ap.parse_args()
    separate()
    a,b = WINDOWS[ENDS.index(args.end)]
    ref = ROOT/'data'/'windows'/f'w-{b}.json'
    known = json.loads(ref.read_text(encoding='ascii'),object_pairs_hook=as_object)
    verify_record(known,a,b)
    require(args.scratch.is_dir(),'missing scratch directory')
    require(shutil.disk_usage(args.scratch).free>4*((bit_length(b//2)+7)//8)+GIB,
            'insufficient disk space')
    with tempfile.TemporaryDirectory(dir=args.scratch) as tmp, ThreadPoolExecutor(args.workers) as pool:
        rec = compute(GMP(),pool,Path(tmp),args.workers,a,b)
        verify_record(rec,a,b)
        for k in rec:
            require(rec[k]==known[k],'calculation disagrees with report for '+k)
    print(f"Confirmed {a} through {b} with word {rec['hex32']}.")

if __name__=='__main__':
    main()
