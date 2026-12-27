"""Compare exact binomial-basis coefficients, not samples of the bound."""
import sys,subprocess
from itertools import product
from pathlib import Path
from math import comb
from predict import clean,red,parse
from alphabet import meta,alphabet_layers,formula


def cases():
    for m in range(1,5):
        for p in product(range(m),repeat=m):
            if not clean(p) or red(p)!=p:continue
            s=''.join(map(str,p))
            yield s,2
            if m<=3:yield s,3
    # Gaps before a high witness, long runs, long strings of singletons.
    for s in ['00121','00221','00231','00321','01123','011234','01234',
              '012345','0123456','00001','00111','01111','00000','000000',
              '10002','10234','10232','11023','10233','11034','02133','10324',
              '20231','12034','13024','22013','11302','10342','02231','003421']:
        p=tuple(map(int,s))
        if red(p)==p and clean(p):yield s,2
    for s,k in [('021',4),('000',4),('011',4),('012',4),('0011',3),('0111',3)]:yield s,k


def verify(exe,s,k):
    p,=parse(s)
    d0=1+max(p)+k
    small=meta(p,k,d0+1)
    large=meta(p,k,d0+2)
    raw=subprocess.run([str(exe)],input=f'{s} {k} {small}\n',encoding='ascii',
                       capture_output=True,timeout=120,check=True)
    coef={}
    for line in raw.stdout.splitlines():
        name,tail,i,j,c=line.split('\t')
        assert name==s and int(tail)==k
        coef[int(i),int(j)]={int(u.split(':')[0]):int(u.split(':')[1]) for u in c.split(',') if u}
    cnt=0
    for i in range(1+small):
        assert not coef[i,0]
        lim=i if i<=large else 1
        calc=alphabet_layers(s,k,i) if i in (small,large) else {}
        for j in range(1,lim+1):
            assert coef[i,j]==calc.get(j,{}),(s,k,i,j,coef[i,j],calc)
            if i<large or (j==1 and i<small):assert not coef[i,j]
            cnt+=1
    for b in range(d0+1,d0+5):
        res=formula(s,k,b)
        i=res['first']-len(p)-k
        assert res['E'] and all(sum(comb(b,d0+j)*coef[i,j].get(h,0) for j in range(i+1))==v
                               for h,v in res['E'].items())
    show=lambda c:','.join(f'{i}:{v}' for i,v in c.items()) or '-'
    print(s,k,d0,small,large,cnt,show(coef[small,1]),
          *(show(coef.get((large,j),{})) for j in [2,3]),sep='\t',flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    exe=Path(sys.argv[1]).resolve()
    print('prefix\tk\tb0\toffset_b0+1\toffset_larger\tlayers\tfirst_C1\tfirst_C2\tfirst_C3')
    for s,k in cases():verify(exe,s,k)
