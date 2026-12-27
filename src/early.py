"""First two possible distribution differences for a general board.
Assumes positive nondecreasing bounds. Works only with stems ending no later
than L+2, never enumerates full host words. Orientation D minus I.
"""
from collections import Counter
from itertools import combinations
from predict import clean,parse,matches
from bounds import opening
from expansion import extend,nonzero


def atom(c,w,base,*shifts):
    if 0 in shifts:return
    if not shifts:c[base]+=w;return
    atom(c,w,base,*shifts[1:])
    atom(c,-w,base+shifts[0],*shifts[1:])


def structure(u,pats):
    occ=list(matches(u,pats))
    M={i for i,v in enumerate(u) if any(a[-1]<i and z>v for a,z in occ)}
    return occ,M


def chains(w,k,inc):
    if k==0:return 1
    return sum(all((x<y if inc else x>y) for x,y in zip(b,b[1:]))
               for b in combinations(w,k))


def selected(pats,flag,minfree):
    """Generate a stem once. Fix one possible high occurrence with the
    required minimum first, then fill the at most few other positions. The witness ends at the last position."""
    n=len(flag)
    seen=set()
    for p in pats:
        m=len(p)
        for block in combinations(range(n-1),m-1):
            j=block+(n-1,)
            rankmax=[flag[j[p.index(t)]]-1 for t in range(max(p)+1)]
            for i in range(len(rankmax)-2,-1,-1):
                rankmax[i]=min(rankmax[i],rankmax[i+1]-1)
            w=[None]*n
            def fill(i,used,ban):
                if i==n:
                    u=tuple(w)
                    if u not in seen:
                        seen.add(u)
                        yield u
                    return
                x=w[i]
                for y in ([x] if x is not None else range(flag[i])):
                    mask=1<<y
                    if not mask&ban:
                        w[i]=y
                        yield from fill(i+1,used|mask,ban|(used&(mask-1)))
                w[i]=x
            def high(a,b):
                i=len(a)
                if i==len(rankmax):
                    for z,x in zip(j,p):w[z]=a[x]
                    yield from fill(0,0,0)
                    return
                for v in range(b,rankmax[i]+1):
                    yield from high(a+(v,),v+1)
            yield from high((),minfree)


def nested(pats,k,flag,L,t):
    """Sum over ordered extremal endings. Incoming histories are counted in
    their original order. Only call a layer after excluding earlier nesting."""
    poly=Counter()
    for u in selected(pats,flag[:t],k):
        if flag[L]-1-len({x for x in u if x<flag[L]-1})<k:continue
        occ,M=structure(u,pats)
        tops=[z for a,z in occ if a[-1]==t-1 and not M.isdisjoint(a)]
        if not tops:continue
        full=max(tops)
        low=sorted(set(range(full))-set(u))
        if len(low)<k:continue
        for S in combinations(low,k):
            c=sum(z>S[-1] for z in tops)
            for direction in [False,True]:
                T=S if direction else S[::-1]
                b=0
                for a,z in occ:
                    if not M.isdisjoint(a):continue
                    values=tuple(x for x in u[a[-1]+1:]+T if x<z)
                    b+=chains(values,k,direction)
                atom(poly,1 if direction else -1,b,c)
    return nonzero(poly)


def prior(u,M,S,k,occ):
    h=len(set(u[i] for i in M))
    if not M:return k,0
    assert h<=k
    if max(u[i] for i in M)>S[0]:return k-h,0
    limit=sorted(set(u[i] for i in M).union(S))[k-1]
    count=sum(z>limit and a[-1]<min(M) for a,z in occ)
    return k-h,count*chains(tuple(u[i] for i in sorted(M)),h,True)


def outer(pats,k,flag,L):
    double=Counter()
    step=Counter()
    for u in selected(pats,flag[:L],k+1):
        occ,M=structure(u,pats)
        if not occ or L-1 in M:continue
        height=max(z for a,z in occ)
        h0=max((z for a,z in occ if a[-1]<L-1),default=-1)
        pre=set(u[i] for i in M)
        unmarked=tuple(x for j,x in enumerate(u) if j not in M)
        free=sorted(set(range(height))-set(u))
        if len(free)+len(pre)<k+1:continue
        for d in [k,k+1]:
            if d==k and not pre:continue
            for S in combinations(free,d):
                if len(pre)+sum(s<h0 for s in S)>k:continue
                p,lam=prior(u,M,S,k,occ)
                B=sum(z>S[-1] for a,z in occ if M.isdisjoint(a))
                assert B
                if d==k:
                    if not lam or not p:continue
                    # An adjacent double occupying positions x,x+1 cannot
                    # cross the separator. All other placements are allowed.
                    w=sum(flag[L+x]*(int(x<=p)-int(k+1-x<=p)) for x in range(1,k+1))
                    atom(step,w,lam,lam,2*B)
                else:
                    A=sum(S[-2]<z<=S[-1] for a,z in occ if M.isdisjoint(a))
                    A+=lam if p>=2 else 0
                    shift=lam if p<2 else 0
                    for v in extend(u,range(height,flag[L+1])):
                        new=[z for a,z in matches(unmarked+(v,),pats) if a[-1]==len(unmarked)]
                        aa=sum(S[-2]<z<=S[-1] for z in new)
                        bb=sum(z>S[-1] for z in new)
                        atom(double,1,shift+A+B+bb,k*B,aa)
                        atom(double,-1,shift+B,A,B,bb)
    return nonzero(double),nonzero(step)


def early(s,k,flag):
    """Return n=None when neither of the available early tests separates.
    It makes no statement beyond L+k+2."""
    assert k>=2 and min(flag)>0 and list(flag)==sorted(flag)
    pats=tuple(p for p in parse(s) if clean(p))
    L=opening(pats,flag,k+1)
    if L is None or L+k+1>len(flag):return {'L':L,'n':None,'E':{}}
    first=nested(pats,k,flag,L,L+1)
    if first:
        assert sum(i*i*c for i,c in first.items())>0
        return {'L':L,'n':L+k+1,'E':first,'nested':first}
    if L+k+2>len(flag):return {'L':L,'n':None,'E':{}}
    second=nested(pats,k,flag,L,L+2)
    if second:assert sum(i*i*c for i,c in second.items())>0
    mix,adj=outer(pats,k,flag,L)
    z=Counter(second)
    z.update(mix)
    z.update(adj)
    z=nonzero(z)
    if flag[L+1]==flag[L+k]:
        assert not adj
        assert bool(z)==bool(second or mix)
    return {'L':L,'n':L+k+2 if z else None,'E':z,'nested':second,'mix':mix,'adjacent':adj}


if __name__=='__main__':
    import sys,json
    s,k,flags=sys.argv[1:]
    print(json.dumps(early(s,int(k),list(map(int,flags.split(',')))),indent=2))
