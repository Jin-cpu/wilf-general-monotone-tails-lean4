"""Finite seed calculations for an arbitrary prefix family. Uses no host counts."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb


def red(w):
    rank={x:i for i,x in enumerate(sorted(set(w)))}
    return tuple(rank[x] for x in w)


def parse(s):
    ps=tuple(tuple(map(int,x)) for x in s.split(','))
    assert all(p and p==red(p) for p in ps), "Use comma-separated reduced digit strings"
    assert len(ps)==len(set(ps))
    return ps


def clean(w):
    return not any(a==c<b for a,b,c in combinations(w,3))


def score(p):
    return len(p)+max(x-i for i,x in enumerate(p))


def clean_words(flag,sentinel=False):
    """Allow a negative initial padding only when enumerating seed words."""
    def visit(w,seen,banned):
        j=len(w)
        if j==len(flag):
            yield w
            return
        if sentinel and not seen:
            yield from visit(w+(-1,),seen,banned)
        for x in range(flag[j]):
            bit=1<<x
            if not banned&bit:
                yield from visit(w+(x,),seen|bit,banned|(seen&(bit-1)))
    yield from visit((),0,0)


def matches(w,pats):
    ix=[i for i,x in enumerate(w) if x>=0]
    for r in set(map(len,pats)):
        for js in combinations(ix,r):
            a=tuple(w[j] for j in js)
            if red(a) in pats:
                yield js,min(a)


def abc(w,pats):
    occ=list(matches(w,pats))
    marked={j for j,x in enumerate(w) if x>=0 and
            any(t[-1]<j and b>x for t,b in occ)}
    keep=[(t,b) for t,b in occ if marked.isdisjoint(t)]
    a=sum(t[-1]<j and b>w[j] for j in marked for t,b in keep)
    return a,len(keep),len(occ)-len(keep)


def single_offset(p):
    """Closed test for a clean nonempty reduced singleton prefix."""
    assert p and p==red(p) and clean(p)
    if p[-1]==0 and p.count(0)==1:return 2
    if len(p)>=2 and p.index(0)==len(p)-2:return 3
    if p[-1]==1 and p.count(1)==1:
        a=p.index(0)
        e=max((v-i for i,v in enumerate(p[:a])),default=-2)
        if score(p)-len(p)-e>=p.count(0):return 3
    return 4


@lru_cache(None)
def seeds(pats):
    pats=tuple(p for p in pats if clean(p))
    if not pats:raise ValueError("All prefixes are redundant.")
    mu=min(map(score,pats))
    one=two=0
    for w in clean_words(range(1,mu+1),True):
        t=sum(1 for _ in matches(w,pats))
        one+=int(t>0)
        two+=t
    assert 0<one<=two
    outer=Counter()
    delta=None
    for delta in (2,3,4):
        if delta==4:break
        for w in clean_words(range(1,mu+delta+1),True):
            a,b,c=abc(w,pats)
            if c:outer[a,b,c]+=1
        if outer:break
    if len(pats)==1:
        p=pats[0]
        assert delta==single_offset(p),(p,delta,single_offset(p))
    return mu,one,two,delta,outer


def G(k):
    return 2*comb(k+2,6)+3*comb(k+2,5)


def H(k):
    return G(k)+2*comb(k+1,3)


def distribution(k,outer):
    coeff=Counter()
    for (a,b,c),n in outer.items():
        coeff[b]+=n
        coeff[b+c]-=n
        coeff[b+k*a]-=n
        coeff[b+c+k*a]+=n
    return {i:x for i,x in sorted(coeff.items()) if x}


def predict(s,k):
    pats=parse(s)
    assert k>=2
    mu,u,v,d,terms=seeds(pats)
    start=mu+2*k+1
    return {'prefix':s,'k':k,'mu':mu,'U':u,'V':v,'first_hit':start,
            'critical':start+4,'gap0':u*G(k),'gap1':v*H(k),
            'strong_length':None if d is None else start+d,
            'early_polynomial':distribution(k,terms) if terms else None}


def g_kernel(k,x,p=None):
    """Difference D minus I for hits, subject to failure of the old p-chain."""
    y=k+2-x
    if p is None:p=k
    if p==k:
        return y*comb(x-1,3)-x*comb(y-1,3)
    def B(a,b):
        return sum(comb(min(a,i),3)-comb(max(0,i-b),3) for i in range(2,p+1))
    return B(x-1,y)-B(y-1,x)


def h_kernel(k,x):
    y=k+2-x
    return g_kernel(k,x)+y*max(0,x-2)-x*max(0,y-2)


def unfinished(w,occ,alphabet,k):
    """Least positive residual for a previously started increasing tail.
    0 means a completed tail, k denotes absence of a proper residual.
    'alphabet' is a sorted list of k+1 unused letters at the first surplus.
    """
    from bisect import bisect_left
    p=k
    for pos,low in occ:
        if pos[-1]+1>=len(w):continue
        # A completing tail has all its letters below low. A longest increasing
        # subsequence with bounded final value follows from patience sorting.
        piles=[]
        for val in w[pos[-1]+1:]:
            if val>=low:continue
            t=bisect_left(piles,val)
            if t==len(piles):piles.append(val)
            else:piles[t]=val
            if len(piles)>=k:return 0
        for j in range(1,min(k,p)):
            if (len(piles)>=k-j and piles[k-j-1]<alphabet[0] and alphabet[j-1]<low):
                p=j
                break
    return p


def flag_constants(s,k,flag):
    """Arbitrary positive, nondecreasing flags. Enumerates eligible stems only."""
    pats=parse(s)
    assert k>=2 and all(x>=1 for x in flag) and list(flag)==sorted(flag)
    v=0
    states=Counter()
    t0=None
    for L in range(1,len(flag)-k-2):
        for w in clean_words(flag[:L]):
            occ=list(matches(w,pats))
            used=set(w)
            mx=max((low for pos,low in occ),default=0)
            unused=sorted(set(range(mx))-used)
            if len(unused)>=k and t0 is None:t0=L
            if len(unused)<=k:continue
            v+=sum(comb(low-sum(y<low for y in used),k+1) for pos,low in occ)
            for alphabet in combinations(unused,k+1):
                p=unfinished(w,occ,alphabet,k)
                states[p]+=1
        if states:break
    if not states:raise ValueError('The supplied flag ends before the threshold.')
    assert states[k]>0
    if L<=t0+1:assert set(states)=={k}
    gap0=gap1=0
    for x in range(1,k+2):
        z=flag[L+x]
        gap0+=z*sum(t*g_kernel(k,x,p) for p,t in states.items())
        gap1+=z*v*h_kernel(k,x)
    assert (gap0>0)==(k>=3 and flag[L+1]<flag[L+k+1])
    assert (gap1>0)==(flag[L+1]<flag[L+k+1])
    return dict(prefix=s,k=k,Lk=t0,L=L,critical=L+k+3,U=sum(states.values()),V=v,
                residual=dict(sorted(states.items())),gap0=gap0,gap1=gap1)


if __name__=='__main__':
    import sys, json
    s,k=sys.argv[1:]
    print(json.dumps(predict(s,int(k)),indent=2))
