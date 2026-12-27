"""First ordinary and first-moment separation for arbitrary nondecreasing
bounds. The finite horizon is the supplied flag. Transition stems are
enumerated only through the requested witness length.
"""
from collections import Counter
from itertools import combinations
from math import comb
from predict import clean,clean_words,parse,matches,unfinished


def threshold(w,pats):
    return max((v for t,v in matches(w,pats)),default=-1)


def opening(pats,flag,s):
    """Minimal stem leaving s lower letters unused. Uses the two packed
    witnesses of the paper. None means impossible within this flag."""
    if not flag:return None
    for l in range(1,len(flag)+1):
        for rho in pats:
            if len(rho)>l or not clean(rho):continue
            first=s+int(flag[0]<=rho[0]+s)
            if all(flag[l-len(rho)+j]>x+first for j,x in enumerate(rho)):return l
    return None


def transition(pats,k,flag,L,limit):
    """Sum binomial(p,3) at the first admissible opening of a new rank.
    Return (None,0,{}) if the permitted horizon is shorter."""
    if L is None or L+1>=len(flag):return None,0,{}
    B=flag[L+1]
    if B<k+4:return None,0,{}
    bases={}
    def stems(l):
        for u in clean_words([min(t,B) for t in flag[:l]]):
            if u[-1]<threshold(u[:-1],pats):continue
            occ=list(matches(u,pats))
            h=max((x for j,x in occ),default=-1)
            used=set(u)
            if h<k+1 or h>=B-2:continue
            low=set(range(h))-used
            if len(low)<k+1:continue
            yield u,occ,h,sorted(low)
    def step(u,h,b,steps):
        for x in range(h,B):
            if not clean(u+(x,)):continue
            v=u+(x,)
            h2=threshold(v,pats)
            if steps==1:
                for y in range(b,h2):
                    if y not in v:yield y
            elif not any(y not in v for y in range(b,h2)):
                yield from step(v,h2,b,steps-1)
    for cost in range(L+1,limit-k-2):
        total=Counter()
        for l in range(L,cost):
            if l not in bases:bases[l]=list(stems(l))
            for u,occ,h,low in bases[l]:
                ends=list(step(u,h,h,cost-l))
                if ends:
                    for D in combinations(low,k+1):
                        for y in ends:
                            p=unfinished(u,occ,D+(y,),k)
                            total[p]+=1
        if total:
            assert total[k]>0
            return cost+k+3,sum(comb(p,3)*w for p,w in total.items()),dict(total)
    return None,0,{}


def thresholds(s,k,flags):
    """Exact first lengths or None through the finite horizon.
    L,J,T are truncated to the part required to decide those lengths.
    In particular a T later than the first moment need not be searched."""
    assert k>=2 and flags and min(flags)>0 and sorted(flags)==list(flags)
    pats=tuple(p for p in parse(s) if clean(p))
    n=len(flags)
    L=opening(pats,flags[:max(0,n-k-3)],k+1)
    if L is None:
        return {'L':None,'J':None,'time':None,'T':None,'first_ordinary':None,
                'first_moment':None,'Tgap':0,'states':{}}
    J=next((j for j in range(L+3,n) if flags[j-1]>flags[L+1]),None)
    time=None if J is None else max(J+1,L+k+3)
    if k>=3:
        T,c,states=transition(pats,k,flags,L,time or n)
        ordinary=T if T is not None else time
    else:T,c,states,ordinary=None,0,{},None
    return {'L':L,'J':J,'time':time,'T':T,'first_ordinary':ordinary,
            'first_moment':time,'Tgap':c,'states':states}
