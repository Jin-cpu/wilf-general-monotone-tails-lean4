"""Evaluate the full first difference from seed layers, independently of hosts.
All maps returned here use D minus I, including their constant term.
The positions in this implementation are zero-based.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from predict import parse,clean,score,matches,G,H,single_offset


def candidates(pats,n,minimum=0,end=None,hole=None):
    """Enumerate clean sentinel words with a high occurrence before 'end'.
    Fill just the unselected positions of an explicitly placed occurrence.
    """
    if end is None:end=n
    seen=set()
    for p in pats:
        if score(p)+minimum>end: continue
        r=len(p)
        # For each rank, first selected position is an upper bound.
        inds=tuple(p.index(x) for x in range(max(p)+1))
        for jj in combinations(range(end),r):
            caps=[jj[i] for i in inds]
            v=caps[-1]
            for i in range(len(caps)-2,-1,-1):
                caps[i]=min(caps[i],caps[i+1]-1)
            if caps[0]<minimum:continue
            word=[None]*n
            def pad(i,used,ban):
                if i==n:
                    z=tuple(word)
                    if z not in seen:
                        seen.add(z)
                        yield z
                    return
                x=word[i]
                if x is not None:
                    b=1<<x
                    if b&ban:return
                    yield from pad(i+1,used|b,ban|(used&(b-1)))
                    return
                if not used:
                    word[i]=-1
                    yield from pad(i+1,used,ban)
                for y in range(i+1):
                    b=1<<y
                    if y==hole or b&ban:continue
                    word[i]=y
                    yield from pad(i+1,used|b,ban|(used&(b-1)))
                word[i]=None
            ranks=[]
            def place(i,a):
                if i==len(inds):
                    for j,h in zip(jj,p):word[j]=ranks[h]
                    yield from pad(0,0,0)
                    return
                for z in range(a,caps[i]+1):
                    if z==hole:continue
                    ranks.append(z)
                    yield from place(i+1,z+1)
                    ranks.pop()
            yield from place(0,minimum)


def nested_stats(w,pats):
    occ=list(matches(w,pats))
    marked=[j for j,x in enumerate(w) if x>=0 and
            any(t[-1]<j and b>x for t,b in occ)]
    keep=[(t,b) for t,b in occ if not set(marked).intersection(t)]
    c=len(occ)-len(keep)
    if not c:return
    a=asc=desc=0
    for t,b in keep:
        vals=[w[j] for j in marked if t[-1]<j and b>w[j]]
        a+=len(vals)
        asc+=sum(x<y for x,y in combinations(vals,2))
        desc+=sum(x>y for x,y in combinations(vals,2))
    assert len(set(w[j] for j in marked))<=2 and a>0 and asc<2*a
    return len(keep),c,a,asc,desc


def extend(w,vals):
    # Appending z creates 010 exactly when z occurred before a larger letter.
    bad=set()
    hi=-1
    for x in reversed(w):
        if x<hi:bad.add(x)
        hi=max(hi,x)
    for z in vals:
        if z not in bad:yield z


def suffix_counts(w,z,pats):
    a=b=0
    for t,low in matches(w+(z,),pats):
        if t[-1]==len(w):
            if low==0:a+=1
            else:b+=1
    return a,b


@lru_cache(maxsize=128)
def layers(pats):
    """The finite tables have no tail-length parameter."""
    pats=tuple(p for p in pats if clean(p))
    if not pats:raise ValueError("Every prefix contains 010.")
    mu=min(map(score,pats))
    E=Counter()
    for w in candidates(pats,mu):
        b=sum(1 for t in matches(w,pats))
        # Legal separator after a first block of raw length one.
        gammas=tuple(sorted(s for z in extend(w,range(mu+2))
                            if (s:=sum(t[-1]==mu for t,c in matches(w+(z,),pats)))))
        E[b,gammas]+=1
    assert E
    N=Counter()
    for delta in (2,3,4):
        h=mu+delta
        if len(pats)==1 and len(set(pats[0]))==1 and len(pats[0])>=4:
            delta=4
            break
        for w in candidates(pats,h,minimum=1,end=h-1):
            sig=nested_stats(w,pats)
            if sig:
                N[sig]+=1
                if delta<4:assert sig[-2:]==(0,0)
        if N:break
    if len(pats)==1:
        assert delta==single_offset(pats[0]),(pats,delta,single_offset(pats[0]))
    F=Counter()
    if delta==4:
        # Shift the free high levels down by k+1. Level 1 is reserved.
        for w in candidates(pats,mu+2,minimum=2,hole=1):
            if 0 not in w:continue
            levels=Counter(low for t,low in matches(w,pats))
            a=levels[0]
            b=sum(levels.values())-a
            assert b
            for z in extend(w,range(2,mu+4)):
                aa,bb=suffix_counts(w,z,pats)
                if aa or (a and bb):F[a,b,aa,bb]+=1
    return mu,delta,E,N,F


def nonzero(c):
    return {i:x for i,x in sorted(c.items()) if x}


def expansion(s,k):
    """Return D-I, with separated contributions and seed statistics."""
    assert k>=2
    mu,delta,E,N,F=layers(parse(s))
    u=sum(E.values())
    v=sum(b*r for (b,g),r in E.items())
    pieces={part:Counter() for part in ['nested','base','separator','partial']}
    def atom(part,coeff,shift,*args):
        # coeff q^shift prod (1 - q^a)
        if 0 in args:return
        if not args:
            pieces[part][shift]+=coeff
            return
        atom(part,coeff,shift,*args[1:])
        atom(part,-coeff,shift+args[0],*args[1:])
    for (b,c,a,i,d),r in N.items():
        X=b+(i if k==2 else 0)
        Y=b+k*a+comb(k,2)*d
        assert X<Y
        atom('nested',r,X,c,Y-X)
    if delta==4:
        for (b,gs),r in E.items():
            atom('base',-r*G(k),0,b)
            atom('base',-r*(2*comb(k+1,3)-2*k+2),b,b)
            atom('base',-r*(2*k-2),2*b,b)
            for g in gs:
                atom('separator',-r,2*b,b,g)
        for (a,b,aa,bb),r in F.items():
            atom('partial',r,a+b+bb,k*b,aa)
            atom('partial',-r,b,a,b,bb)
    c=Counter()
    for t in pieces.values():c.update(t)
    assert sum(c.values())==0
    assert -c[0]==(u*G(k) if delta==4 else 0)
    assert sum(i*x for i,x in c.items())==(v*H(k) if delta==4 else 0)
    assert nonzero(c)
    return {'prefix':s,'k':k,'mu':mu,'U':u,'V':v,'first_hit':mu+2*k+1,
            'offset':delta,'strong_length':mu+2*k+1+delta,'gap0_at_N':u*G(k),
            'gap1_at_N':v*H(k),'D_minus_I':nonzero(c),
            'pieces':{i:nonzero(t) for i,t in pieces.items()}}


if __name__=='__main__':
    import sys,json
    if not __debug__:raise RuntimeError('Run without -O.')
    s,k=sys.argv[1:]
    print(json.dumps(expansion(s,int(k)),indent=2))
