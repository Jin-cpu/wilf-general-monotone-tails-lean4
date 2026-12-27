#!/usr/bin/env python3
"""Build two independent Rust enumerators and compare all shipped tables.
Requires Python 3.10+ and rustc with edition 2021. No packages or network.
Use python -B reproduce.py --quick for a short check.
"""
from __future__ import annotations
import argparse,hashlib,os,re,shutil,subprocess,sys,tempfile,time
from pathlib import Path

ROOT=Path(__file__).resolve().parent
SRC=ROOT/'src'
PY=sys.executable
ENV=dict(os.environ,PYTHONUTF8='1',PYTHONDONTWRITEBYTECODE='1')
TESTS=[
  ('standard.tsv','compare.py','D','standard'),
  ('flags.tsv','compare.py','D','flags'),
  ('platforms.tsv','compare.py','D','platforms'),
  ('bounds.tsv','check_bounds.py','D'),
  ('late.tsv','late.py','D'),
  ('early.tsv','check_early.py','D'),
  ('pairs.tsv','check_pairs.py','D'),
  ('fixed.tsv','check_alphabet.py','S'),
  ('profile.tsv','check_profile.py','D'),
  ('blocks.tsv','check_blocks.py'),
  ('fibres.txt','test_fibres.py','5'),
  ('constant.tsv','constant.py','10')]

def digest(b):return hashlib.sha256(b).hexdigest()

def invoke(args):
    # With the Windows guard the limit covers the entire job and its children.
    wrapper=([PY,'-B',str(ROOT/'lean'/'safe_lean.py'),'--max-mb','4096',
             '--timeout','360','--'] if os.name=='nt' else [])
    t=time.monotonic()
    result=subprocess.run(wrapper+list(map(str,args)),env=ENV,cwd=ROOT,capture_output=True,
                          timeout=375 if wrapper else 360)
    sec=time.monotonic()-t
    msg=result.stderr.decode('utf8','replace')
    if result.returncode or (wrapper and 'status=OK exit=0' not in msg):
        print(msg,file=sys.stderr)
        raise SystemExit('FAILED: '+' '.join(map(str,args[:4])))
    peak=re.search(r'PeakJobMemoryUsed=([0-9.]+)MB',msg)
    if 'adjacent_checks' in msg:
        assert 'adjacent_checks 510' in msg
    return result.stdout.replace(b'\r\n',b'\n'),f'{sec:.2f}',(peak[1] if peak else '-')


def main():
    if not __debug__:raise SystemExit('Do not use -O.')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out',type=Path,help='New directory to keep reproduced tables and run.tsv')
    ap.add_argument('--quick',action='store_true')
    ap.add_argument('--only',nargs='+',choices=[Path(x[0]).stem for x in TESTS])
    ap.add_argument('--generate',action='store_true',help='Create fresh output without comparing to data/. Requires --out.')
    a=ap.parse_args()
    if a.generate and not a.out:ap.error('Use --out for a fresh comparison set.')
    if not shutil.which('rustc'):raise SystemExit('rustc is required on PATH.')
    if a.out:
        a.out=a.out.resolve()
        a.out.mkdir(parents=True,exist_ok=False)
    todo=a.only or (['flags','platforms','late','blocks'] if a.quick else None)
    logs=['task\tseconds\tpeak_job_MiB\tdata_rows\tsha256']
    def record(name,sec,peak,rows='-',sig='-'):
        logs.append('\t'.join(map(str,[name,sec,peak,rows,sig])))
        if a.out:(a.out/'run.tsv').write_text('\n'.join(logs)+'\n',encoding='utf8',newline='\n')
        print(f'PASS {name:17s} {sec:>7s}s {peak:>8s} MiB rows={rows}',flush=True)
    print(sys.version.splitlines()[0],flush=True)
    print(subprocess.check_output(['rustc','--version'],text=True,timeout=20).strip(),flush=True)
    with tempfile.TemporaryDirectory(prefix='wilf-',dir=ROOT) as temp:
        progs={}
        for typ,name in [('D','direct'),('S','support')]:
            if not any(typ in t[2:] and (not todo or Path(t[0]).stem in todo) for t in TESTS):continue
            exe=Path(temp)/(name+('.exe' if os.name=='nt' else ''))
            _,sec,peak=invoke(['rustc','--edition=2021','-C','overflow-checks=on','-O',SRC/(name+'.rs'),'-o',exe])
            record('compile-'+name,sec,peak)
            progs[typ]=exe
        for file,script,*args in TESTS:
            if todo and Path(file).stem not in todo:continue
            data,sec,peak=invoke([PY,'-B',SRC/script]+[progs.get(z,z) for z in args])
            if not data:raise SystemExit('No data in '+file)
            if a.out:(a.out/file).write_bytes(data)
            if not a.generate:
                ref=(ROOT/'data'/file).read_bytes().replace(b'\r\n',b'\n')
                if ref!=data:raise SystemExit(f'{file}: expected {digest(ref)} but computed {digest(data)}')
            rows=len(data.splitlines())-int(file.endswith('.tsv'))
            record(file,sec,peak,rows,digest(data))
    print(('Generated' if a.generate else 'Matched')+' all requested tables.',flush=True)


if __name__=='__main__':main()
