"""Checks for delayed increases of a nondecreasing position bound."""
import sys
from pathlib import Path
from itertools import combinations,product
from compare import execute
from predict import flag_constants


def suffix_total(places,alphabet,target):
    """Number of readings of a fixed increasing tuple across clean blocks."""
    def go(w,seen,banned):
        i=len(w)
        if i==len(places):
            return sum(t==target for t in combinations(w,len(target)))
        value=0
        if places[i]==1:
            banned=seen
        for v in range(1,alphabet+1):
            if not (banned>>v)&1:
                value+=go(w+(v,),seen|(1<<v),banned|(seen&((1<<v)-1)))
        return value
    return go((),0,0)


def local_test():
    trials=0
    for alphabet in range(2,5):
        for j in range(1,alphabet):
            for n in range(j,j+4):
                for bits in product((0,1),repeat=n-1):
                    f={a:suffix_total((1,)+bits,alphabet,a)
                       for a in combinations(range(1,alphabet+1),j)}
                    for a,t in f.items():
                        for i in range(j):
                            if a[i]+1==alphabet+1 or a[i]+1 in a:continue
                            aa=a[:i]+(a[i]+1,)+a[i+1:]
                            assert f[aa]>=t,(bits,a,aa,f)
                            trials+=1
    print('adjacent_checks',trials,file=sys.stderr)


def jump_cases():
    for s,k,B in [('0',2,4),('0',3,5),('0',3,6),('00',2,4),('01',2,5),
                  ('10',2,5),('00,10',2,5),('0,01',2,4),('0000',2,4),
                  ('0',4,6),('01',3,6),('00',3,5)]:
        for pad in [0,1]:
            if B+pad>=7:continue
            initial=[1]*pad
            cap=B+pad
            base=initial+[cap]*16
            info=flag_constants(s,k,base)
            N=info['critical']
            for dt in [0,1,2]:
                if cap>=6 and N+dt>=11:continue
                J=N+dt
                yield s,k,base[:J-1]+[cap+1,cap+2],info['L'],J


def check(exe):
    print('prefix\tk\tflag\tL\tJ\tfirst_moment_separation\tgap1\tgap0')
    for s,k,flag,L,J in jump_cases():
        n=max(L+k+3,J+1)
        rows=execute(exe,s,k,n,flag)
        assert all(r['gap1']==0 for r in rows[:-1]) and rows[-1]['gap1']>0
        print(s,k,','.join(map(str,flag)),L,J,n,rows[-1]['gap1'],rows[-1]['gap0'],
              sep='\t',flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O.')
    local_test()
    check(Path(sys.argv[1]).resolve())
