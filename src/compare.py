"""Cross-check the formulas against the direct position-choice traversal."""
from pathlib import Path
import sys,csv,subprocess,io
from itertools import product
from predict import clean,red,predict,flag_constants
from expansion import expansion

HERE=Path(__file__).resolve().parent

def execute(exe,s,k,n,flags=None):
    cmd=[str(exe),s,str(k),str(n)]
    if flags:cmd.append(','.join(map(str,flags)))
    out=subprocess.check_output(cmd,timeout=300).decode('ascii')
    rows=list(csv.DictReader(io.StringIO(out),delimiter='\t'))
    assert len(rows)==n+1
    return [{j:(int(v) if j!='histDminusI' else {
                int(t.split(':')[0]):int(t.split(':')[1])
                for t in v.split(',') if t}) for j,v in r.items()} for r in rows]


def compare(exe,s,k,flags=None):
    z=predict(s,k) if not flags else flag_constants(s,k,flags)
    n=z['critical']
    rows=execute(exe,s,k,n,flags)
    assert all(r['gap0']==r['gap1']==0 for r in rows[:-1]),(z,rows)
    last=rows[-1]
    assert all(last[a]==z[a] for a in ('gap0','gap1')),(z,last)
    if 'first_hit' in z:
        assert next(r['n'] for r in rows if r['hitI'] or r['hitD'])==z['first_hit']
        assert rows[z['first_hit']]['hitI']==z['U']
        assert rows[z['first_hit']]['firstI']==z['V']
        assert rows[z['first_hit']]['hitD']==z['U']
        assert rows[z['first_hit']]['firstD']==z['V']
    if z.get('strong_length'):
        t=z['strong_length']
        assert next(r['n'] for r in rows if r['histDminusI'])==t,(s,k,z,rows)
        full=expansion(s,k)
        poly=full["D_minus_I"].copy()
        assert -poly.pop(0,0)==rows[t]["gap0"]
        assert rows[t]['histDminusI']==poly,(z,full,rows[t])
        assert sum(i*i*c for i,c in poly.items())==rows[t]['gap2']
        if t<n:
            assert rows[t]['histDminusI']==z['early_polynomial'],(z,rows[t])
            assert rows[t]['gap2']>0
    t=next((r['n'] for r in rows if r['histDminusI']),None)
    poly={} if not t else {0:-rows[t]['gap0'],**rows[t]['histDminusI']}
    if t:assert sum(poly.values())==0
    encoded=','.join(f'{j}:{d}' for j,d in poly.items() if d) or '-'
    return [s,k,('-' if not flags else ','.join(map(str,flags))),z.get('mu','-'),
            z['U'],z['V'],n,last['hitI'],last['hitD'],last['gap0'],last['firstI'],
            last['firstD'],last['gap1'],z.get('strong_length') or '-',
            t or '-',z.get('residual','-'),last['secondI'],last['secondD'],
            rows[t]['gap2'] if t else '-',encoded]

def cases(name):
    if name in ('standard','small','full'):
        for k in range(2,{'standard':7,'small':5,'full':9}[name]):yield '0',k,None
        for s in ['00','01','10','00,01','01,10','00,01,10','0,00,01','0,10']:
            for k in ([2,3] if name!='small' else [2]):yield s,k,None
        for m in range(3,5 if name!='small' else 4):
            for p in product(range(m),repeat=m):
                if red(p)!=p or not clean(p):continue
                if (len(p)+max(v-i for i,v in enumerate(p)))>({'standard':5,'small':4,'full':6}[name]):continue
                yield ''.join(map(str,p)),2,None
        if name!='small':
            for s,k in [('021',3),('101',3),('012',3),('110',3),('021,101',3),('000',3),('011',3),('0000',3),('0000',4),('00000',2),('00000',3),('000000',2),('012,000',3),('011,012',3),('000,011,012',2)]:yield s,k,None
    elif name=='flags':
        for flag in [[1,3,4,6,7,9,10,11,12,14,16,17,19],
                     [1,2,5,6,8,9,11,13,14,15,16,17,18],
                     [1,2,6,6,6,7,7,8,9,9,10,11,11],
                     [1,6,6,6,6,6,6,6,6,6],
                     [5,5,6,7,9,10,10,11,12,12,13,13,14]]:
            for s,k in [('0',2),('0',3),('00',3),('01',2),('00,01',3),('0,01',3)]:
                if len(flag)==10 and s!='0':continue
                # Keep only flags long enough to test the threshold.
                try:L=flag_constants(s,k,flag)['critical']
                except ValueError: continue
                yield s,k,flag[:L]
    elif name=='platforms':
        for k in [2,3,4]:
            for j in [1,2,3]:
                for jump in [1,2,3]:
                    flag=[1]+[k+2]*(1+j)+[k+2+jump+i for i in range(k+4)]
                    yield '0',k,flag
        for s,k in [('00',2),('01',2),('10',2),('00,01',3),('0,01',3),('01,10',3),('0,10',3),('00',3)]:
            for m in (2,3):
                flag=[1]+[k+2]*m+[k+5+i for i in range(k+6)]
                try:n=flag_constants(s,k,flag)['critical']
                except ValueError:continue
                yield s,k,flag[:n]
    else:raise ValueError(name)

def main(exe,name):
    f=csv.writer(sys.stdout,delimiter='\t',lineterminator='\n')
    f.writerow('prefix k flag mu U V N hitI hitD gap0 firstI firstD gap1 predicted_strong observed_strong residual secondI secondD gap2_at_strong E_at_strong'.split())
    for s,k,flag in cases(name):
        f.writerow(compare(exe,s,k,flag))
        sys.stdout.flush()

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O.')
    main(Path(sys.argv[1]).resolve(),sys.argv[2] if len(sys.argv)>2 else 'small')
