"""Independent finite verification of the disjoint-support block lemma.
Enumerate every contracted filling of the small admissible profiles by positions.
Use direct combinations of k runs for both monotone tails. No order recurrence.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb
import sys

def splits(m,r):
    for t in combinations(range(1,m),r-1):
        yield tuple(y-x for x,y in zip((0,)+t,t+(m,)))

def words(s,c,d):
    capacity=[h for h,l in zip(c,s) for _ in range(l)]
    start = {sum(s[:j]) for j in range(1,len(s))}
    m=sum(s)
    def gen(w,seen,banned):
        i=len(w)
        if len(seen)+m-i<d:return
        if i==m:
            yield w
            return
        if i in start:banned=seen
        for x in range(1,capacity[i]+1):
            if x in banned or (i and w[-1]==x):continue
            yield from gen(w+(x,),seen|{x},banned|{a for a in seen if a<x})
    return gen((),set(),set())

def delta(w,cap,k):
    inc=dec=False
    for pos in combinations(range(len(w)),k):
        a=[w[j] for j in pos]
        if a[-1]<=cap[pos[0]] and all(x<y for x,y in zip(a,a[1:])):inc=True
        if all(x>y for x,y in zip(a,a[1:])):dec=True
    return int(dec)-int(inc)

def check(k):
    # Only useful blocks. Capacities are relative to their combined alphabet.
    # d >= k, c1 >= k. A one-block instance is checked by reversal.
    total=0
    exceptions={}
    counts=Counter()
    for m in range(k,k+4):
        for d in range(k,m+1):
            for r in range(2, min(d,2*k+5-k-m)+1):
                for s in splits(m,r):
                    for t in combinations_with_replacement(range(k,d+1),r-1):
                        c=t+(d,)
                        if c[0]+m+r-1>2*k+4:continue
                        cap=[h for h,l in zip(c,s) for _ in range(l)]
                        a=b=0
                        for w in words(s,c,d):
                            a+=1
                            b+=delta(w,cap,k)
                        if not a:continue
                        counts['profiles']+=1
                        counts['fillings']+=a
                        exp=0
                        if r==2 and d==k+1 and c[0]==d and m==k+2:
                            x,y=s
                            exp=y*comb(x-1,3)-x*comb(y-1,3)
                        assert b==exp,(k,s,c,b,exp)
                        if b:
                            exceptions[s]=b
                            total+=b*(s[0]+2)
    assert total==2*comb(k+2,6)+3*comb(k+2,5)
    print(k,dict(counts),'exceptions',exceptions,'gap',total,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    for k in range(2,int(sys.argv[1]) + 1 if len(sys.argv)>1 else 5):check(k)
