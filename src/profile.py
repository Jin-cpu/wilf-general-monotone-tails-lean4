"""Two high occurrences on a fixed alphabet.
Enumerate only unions of the two copies using greedy readings.
The rows on the shortest feasible lengths agree with the larger conceptual
table of the paper. A row is a reduced word, never a pair of embeddings.
"""
from functools import lru_cache
from itertools import combinations
from math import comb
from predict import clean,parse,matches


def merge(x,y,limit):
    """Read x before the final position and y at that position.
    Each retained position supplies the next letter of at least one copy."""
    n,m=len(x),len(y)
    def go(i,j,word,used,ban):
        if j==m:
            yield word
            return
        if len(word)+max(n-i+1,m-j)>limit:return
        for v in sorted(({x[i]} if i<n else set())|{y[j]}):
            bit=1<<v
            if ban&bit:continue
            a=i+int(i<n and x[i]==v)
            b=j+int(y[j]==v)
            if b==m and i<n:continue
            yield from go(a,b,word+(v,),used|bit,ban|(used&(bit-1)))
    yield from go(0,0,(),0,0)


def events(u,pats):
    q={}
    for a,b in matches(u,pats):
        e=a[-1]+1
        q[e]=max(b,q.get(e,-1))
    if not q:return
    t=min(q)
    if q[t]!=0 or q.get(len(u),0)<=0:return
    if any(b>0 and e<len(u) for e,b in q.items()):return
    return t,q[len(u)]


@lru_cache(maxsize=200)
def profile(s):
    pats=tuple(p for p in parse(s) if clean(p))
    if not pats:raise ValueError('No clean prefix')
    m=max(map(len,pats))
    lo=min(max(p)+1 for p in pats)
    hi=max(max(p)+1 for p in pats)
    limit=2*m
    out={}
    for d in range(lo+1,2*hi+1):
        if d>limit:break
        keep={}
        for x in pats:
            for y in pats:
                a,b=max(x)+1,max(y)+1
                if not max(a,b+1)<=d<=a+b:continue
                for X in combinations(range(1,d),a-1):
                    A=(0,)+X
                    missing=set(range(1,d))-set(X)
                    for common in combinations(X,b-len(missing)):
                        Y=sorted(missing.union(common))
                        H=tuple(A[j] for j in x)
                        J=tuple(Y[j] for j in y)
                        for u in merge(H,J,limit):
                            if len(u)>limit or u in keep:continue
                            f=events(u,pats)
                            if not f:continue
                            t,h=f
                            if len(u)<limit:
                                keep.clear()
                                limit=len(u)
                            keep[u]=(limit-t)*h
        if keep:
            out[d]=(limit,len(keep),sum(keep.values()))
    assert lo+1<=min(out)<=2*lo
    return out


def ordinary(s,k,b):
    if k<=2:return None,0
    v=profile(s)
    n=min((l for d,(l,r,w) in v.items() if d+k+2<=b),default=None)
    if n is None:return None,0
    return k+3+n,comb(k,3)*sum(w*comb(b,d+k+2) for d,(l,r,w) in v.items() if l==n)


if __name__=='__main__':
    import sys,json
    if not __debug__:raise RuntimeError("Enable assertions")
    s,k,b=sys.argv[1:]
    print(json.dumps({'table':profile(s),'ordinary':ordinary(s,int(k),int(b))},indent=2))
