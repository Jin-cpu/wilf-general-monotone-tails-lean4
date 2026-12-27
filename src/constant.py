"""Closed form for a constant prefix of multiplicity h>=4.
A sparse coefficient map includes the constant term. Orientation is D - I.
The local audit enumerates permutations with a chain of length d-1 and
expands them directly, without using the rotation weight formulas.
"""
from collections import Counter
from itertools import combinations
from math import comb
from predict import G,H,g_kernel,h_kernel


def sparse(a):
    return {j:n for j,n in sorted(a.items()) if n}


def coefficients(k):
    c3=2*k-1
    c2=H(k)-G(k)+1-2*c3
    c1=G(k)-c2-c3
    return c1,c2,c3


def constant(k,h):
    assert k>=2 and h>=4
    a,b,c=coefficients(k)
    return sparse({0:-G(k),1:a,2:b,3:c,h+2:1,h+3:-1})


def moment(poly,r):
    assert r>=1
    return sum(j**r*n for j,n in poly.items())


def double_root(k):
    """The square-moment gap is double_root(k) - 2*h."""
    return G(k)+6*comb(k+1,3)+4*k-4


def trial_perms(d):
    # Delete one value from the sorted word and reinsert it in any position.
    pts=tuple(range(1,d+1))
    seen=set()
    for c in pts:
        tail=tuple(z for z in pts if z!=c)
        for j in range(d):
            w=tail[:j]+(c,)+tail[j:]
            if w not in seen:
                seen.add(w)
                yield w


def extra(w,endpoints):
    for lo,hi in endpoints:
        for j in range(lo+1,hi):
            for i in range(j-1,lo-1,-1):
                if w[i]>w[j]:break
                yield w[:i]+(w[j],)+w[i:]


def readings(w,k):
    # Count increasing subwords by positions, not by distinct value sets.
    return sum(all(u<v for u,v in zip(t,t[1:])) for t in combinations(w,k))


def local(k,x):
    """I polynomials for split x,y. Also count hits starting in either part."""
    d=k+1
    y=k+2-x
    z=Counter()
    for w in trial_perms(d):
        for s in (x-1,x):
            ranges=((0,s),) if s==x-1 else ((s,d),)
            for u in extra(w,ranges):
                t=readings(u,k)
                assert len(u)==d+1 and t>0
                last=readings(u[x:],k) if x==1 else 0
                first=readings(u[:x],k) if y==1 else 0
                z[t,first,last]+=1
    return z


def check(k,h=5):
    gap=Counter()
    inc={x:local(k,x) for x in range(1,k+2)}
    for x in inc:
        y=k+2-x
        p=Counter()
        # Reverse the entire filling for D. For z equal to the high value,
        # the second block alone has h additional choices of high prefix.
        for t,f,l in inc[x]:
            s=inc[x][t,f,l]
            p[t]-=s
            gap[t]-=(x+1)*s
            gap[t+h*l]-=s
        for t,f,l in inc[y]:
            s=inc[y][t,f,l]
            p[t]+=s
            gap[t]+=(x+1)*s
            gap[t+h*f]+=s
        assert sum(p.values())==g_kernel(k,x)
        assert moment(p,1)==h_kernel(k,x)
        assert p[3]==int(x>=3)-int(y>=3)
        assert set(sparse(p))<={1,2,3}
    gap[0]=-sum(gap.values())
    assert sparse(gap)==constant(k,h),(k,gap,constant(k,h))
    assert moment(gap,2)==double_root(k)-2*h,(k,moment(gap,2),double_root(k)-2*h)
    return sparse(gap)


if __name__=='__main__':
    import sys
    if not __debug__:raise RuntimeError('Run without -O.')
    print("k\tG\tH\tC1\tC2\tC3\t2h_at_zero\th_at_zero\tlocal_D_minus_I_h5")
    for k in range(2,1+(int(sys.argv[1]) if len(sys.argv)>1 else 10)):
        z=double_root(k)
        print(k,G(k),H(k),*coefficients(k),z,z//2 if z%2==0 else '-',check(k),sep='\t',flush=True)
