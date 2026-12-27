"""Constant-bound criterion and coefficients in the basis binom(b,w+k+i).
A table uses only the high prefix. No slots of the low tail are generated.
Examples: python alphabet.py 021 2 6     python alphabet.py 021 2 7.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations,product
from math import comb
from predict import clean,parse,matches
from expansion import nonzero
from early import atom,chains,structure


def meta(p,k,b):
    assert p and clean(p) and k>=2 and b>0
    m=len(p)
    w=max(p)+1
    if b<=w+k:return None
    a=p.index(0)+1
    if a==m:return 1
    if a==m-1 or (p[-1]==1 and p.count(1)==p.count(0)==1 and b>=w+k+2):return 2
    return 3


def lifted(p,d):
    for ranks in combinations(range(d),1+max(p)):
        yield tuple(ranks[i] for i in p)


def high_seeds(p,i):
    """Words on exactly w+i levels. The nested witness fits before the end."""
    w=max(p)+1
    d=w+i
    for x in lifted(p,d):
        if min(x)==0:continue
        missing=set(range(d))-set(x)
        yield x,missing,d


@lru_cache(maxsize=200)
def nest(p,i):
    m=len(p)
    pats=(p,)
    rows=Counter()
    for t in range(1,i+1):
        seen=set()
        for H,missing,d in high_seeds(p,t):
            for vals in product(range(d),repeat=i):
                if not missing.issubset(vals):continue
                for gaps in combinations(range(m+i-1),i-1):
                    G=gaps+(m+i-1,)
                    u=list(H)
                    for j,v in zip(G,vals):u.insert(j,v)
                    u=tuple(u)
                    if u in seen or not clean(u):continue
                    seen.add(u)
                    occ,M=structure(u,pats)
                    outer=[(a,h) for a,h in occ if M.isdisjoint(a)]
                    c=sum(a[-1]==len(u)-1 and not M.isdisjoint(a) for a,h in occ)
                    if not c:continue
                    counts=[]
                    for asc in (False,True):
                        for j in (1,2,3):
                            counts.append(sum(chains([x for x in u[a[-1]+1:] if x<h],j,asc)
                                              for a,h in outer))
                    rows[t,len(outer),c,tuple(counts)]+=1
    return rows


@lru_cache(maxsize=200)
def rows(p):
    m=len(p)
    w=max(p)+1
    sep,mix=Counter(),Counter()
    pats=(p,)
    for extra in [0,1]:
        for H in lifted(p,w+extra):
            for z in range(min(H),w+extra):
                if len(set(H+(z,)))!=w+extra or not clean(H+(z,)):continue
                g=sum(a[-1]==m for a,h in matches(H+(z,),pats))
                if g:sep[1+extra,g]+=1
                if p.count(0)>1:continue
                for j in range(m):
                    v=tuple(x+1 for x in H)
                    word=v[:j]+(0,)+v[j:]
                    a=sum(h==0 for a,h in matches(word,pats))
                    ap=sum(h==0 and a[-1]==m+1 for a,h in matches(word+(z+1,),pats))
                    if ap or (a and g):mix[2+extra,a,ap,g]+=1
    return sep,mix


def alphabet_layers(s,k,i):
    """Return E at the first separating offset i, grouped by #extra letters.
    The formula at i=3 is only used for b where earlier nesting is absent.
    """
    (p,)=parse(s)
    assert clean(p) and i in (1,2,3) and k>=2
    c={j:Counter() for j in range(1,i+1)}
    for (j,b,n,t),freq in nest(p,i).items():
        X=b+(t[k+2] if k<=3 else 0)
        Y=b+sum(t[v-1]*comb(k,v) for v in range(1,4))
        assert Y>X
        atom(c[j],freq,X,n,Y-X)
    if i==3:
        sep,mix=rows(p)
        for (j,g),n in sep.items():atom(c[j],-n,2,1,g)
        for (j,a,ap,g),n in mix.items():
            atom(c[j],n,a+1+g,k,ap)
            atom(c[j],-n,1,a,1,g)
    return {j:nonzero(poly) for j,poly in c.items() if meta(p,k,k+max(p)+1+j)==i}


def formula(s,k,b):
    (p,)=parse(s)
    i=meta(p,k,b)
    if not i:return {'first':None,'E':{}}
    d=k+1+max(p)
    z=Counter()
    for j,poly in alphabet_layers(s,k,i).items():
        for h,c in poly.items():z[h]+=comb(b,d+j)*c
    assert z.total()==0 and z[0]==0 and sum(h*c for h,c in z.items())==0
    assert nonzero(z)
    return {'first':len(p)+k+i,'E':nonzero(z)}


if __name__=='__main__':
    import sys,json
    s,k,b=sys.argv[1:]
    print(json.dumps(formula(s,int(k),int(b)),indent=2))
