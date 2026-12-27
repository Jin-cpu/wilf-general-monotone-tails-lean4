"""Strong separation within the family R skew D_j skew I_k.
The coefficient uses only core seeds of length at most s+2.
"""
from collections import Counter
from predict import parse,score,clean,matches
from expansion import candidates


def peel(s):
    (p,)=parse(s)
    if not clean(p):raise ValueError('Redundant prefix')
    r=0
    while p and p[-1]==0 and p.count(0)==1:
        p=tuple(i-1 for i in p[:-1])
        r+=1
    return p,r


def pair_coefficient(p):
    if not p:return 3
    mu=score(p)
    pats=(p,)
    assert p[-1]!=0 or p.count(0)>1
    W=Z=0
    for w in candidates(pats,mu):
        b=sum(1 for t in matches(w,pats))
        v=tuple(-1 if x<0 else x+1 for x in w)
        for x in range(0,mu+3):
            u=v+(0,x)
            if clean(u):
                W+=(1+(x==0))*b*sum(t[-1]==mu+1 for t,h in matches(u,pats))
    for w in candidates(pats,mu+2,minimum=2,hole=1):
        if 0 not in w:continue
        Z+=sum(h==2 for t,h in matches(w,pats))*sum(h==0 for t,h in matches(w+(1,),pats))
    assert W>0
    return W+Z


def offset2(p,j,k):
    out=Counter()
    if not j or k==1:return {}
    mult=[1] if not p else [sum(1 for t in matches(w,(p,))) for w in candidates((p,),score(p))]
    for b in mult:
        out[b]+=1
        out[b*(1+j)]-=1
        out[b*(1+k)]-=1
        out[b*(1+j+k)]+=1
    return {t:v for t,v in sorted(out.items()) if v}


def pair_test(s,t,a,b):
    from predict import single_offset
    p,r=peel(s)
    assert 1<=a<b<=t
    n0=score(parse(s)[0])+2*t+1
    total=t+r
    if a==1 and b==total:delta=single_offset(p)
    elif a>=2 and a+b==total:delta=3
    else:delta=2
    n=n0+delta
    res={'prefix':s,'t':t,'a':a,'b':b,'n0':n0,'strong':n,
         'ordinary':None if a==1 and b==2 else n0+4,'first_moment':n0+4}
    if delta==2:
        x=Counter(offset2(p,total-b,b))
        x.subtract(offset2(p,total-a,a))
        res['square_a_minus_b']=sum(i*i*c for i,c in x.items())
        assert res['square_a_minus_b']!=0
    elif a>=2:
        res['square_a_minus_b']=2*(b-a)*pair_coefficient(p)
    return res


if __name__=='__main__':
    import sys,json
    s,t,a,b=sys.argv[1:]
    print(json.dumps(pair_test(s,int(t),int(a),int(b)),indent=2))
