"""Compare the shifted-prefix formula with independent position readings."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys
from compare import execute
from predict import parse
from pairs import pair_test,peel,pair_coefficient,offset2


def check(exe):
    print('prefix\tt\ta\tb\tn0\tstrong\tsquare_a_minus_b\tLambda\tpositive_degree_terms_Fa_minus_Fb')
    @lru_cache(maxsize=100)
    def relative(s,t,k,n):
        # F of the common decreasing pattern minus F_k, on positive powers
        if k==1:
            return [Counter() for i in range(n+1)]
        j=t-k
        q=''.join(map(str,[x+j for x in parse(s)[0]]+list(range(j-1,-1,-1))))
        return [Counter(r['histDminusI']) for r in execute(exe,q,k,n)]
    for s,t in [('0',3),('0',4),('10',3),('0',5),('00',3),('00',5),
                ('01',5),('021',3),('0000',2),('00000',2)]:
        p,r=peel(s)
        for a in range(1,t):
            for b in range(a+1,t+1):
                pred=pair_test(s,t,a,b)
                n=pred['strong']
                # Keep the independent test short enough on large alphabets.
                if n>15 and not (a==2 and b==3):continue
                x=relative(s,t,a,n)
                y=relative(s,t,b,n)
                assert x[:-1]==y[:-1] and x[-1]!=y[-1], (pred,x,y)
                diff=y[-1].copy()
                diff.subtract(x[-1])
                z=sum(i*i*c for i,c in diff.items())
                if 'square_a_minus_b' in pred:assert z==pred['square_a_minus_b'],(pred,z)
                if n==pred['n0']+2:
                    d=Counter(offset2(p,t+r-b,b))
                    d.subtract(offset2(p,t+r-a,a))
                    assert diff==d,(pred,d,diff)
                lam=pair_coefficient(p) if a>=2 and a+b==t+r else '-'
                print(s,t,a,b,pred['n0'],n,z,lam,
                      ','.join(f'{i}:{c}' for i,c in sorted(diff.items()) if c),sep='\t',flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    check(Path(sys.argv[1]).resolve())
