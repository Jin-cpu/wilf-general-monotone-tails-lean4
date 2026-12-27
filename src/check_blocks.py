"""Direct checks of the two local signed gaps and the plane-forest comparison."""
from bisect import bisect_left
from functools import lru_cache
from itertools import permutations
from math import comb
from predict import g_kernel
from test_fibres import splits,words


def lis(values):
    piles=[]
    for x in values:
        j=bisect_left(piles,x)
        if j==len(piles):piles.append(x)
        else:piles[j]=x
    return len(piles)


def residual(k):
    for x in range(1,k+2):
        y=k+2-x
        v=[0]*(k+1)
        total=0
        for w in words((x,y),(k+1,k+1),k+1):
            total+=1
            for sign,u in [(-1,w),(1,w[::-1])]:
                if lis(u)<k:continue
                p=1
                for a in u:
                    if a==p:p+=1
                for j in range(p,k+1):v[j]+=sign
        expected=[g_kernel(k,x,j) for j in range(k+1)]
        assert v==expected,(k,x,v,expected)
        print('residual',k,x,total,','.join(map(str,v)),sep='\t',flush=True)


def transition(k,blocks):
    d=k+2
    total=0
    v=[0]*(k+1)
    # 'blocks-1' occupied gaps before the final cut. Empty earlier gaps
    # only multiply a zero difference for blocks>2.
    for sl in splits(k+3,blocks):
        capacities=(d-1,)*(blocks-1)+(d,)
        for w in words(sl,capacities,d):
            total+=1
            for sign,u,final in [(-1,w,w[-sl[-1]:]),(1,w[::-1],w[-sl[-1]:][::-1])]:
                if lis(a for a in u if a<d)<k and lis(final)<k:continue
                p=1
                for a in u:
                    if a==p:p+=1
                for j in range(p,k+1):v[j]+=sign
    assert v==[(comb(p,3) if blocks==2 else 0) for p in range(k+1)],(k,blocks,v)
    print('transition',k,blocks,total,','.join(map(str,v)),sep='\t',flush=True)


@lru_cache(None)
def sizes(n):
    # Store the subtree size at each postorder position.
    if n==0:return ((),)
    return tuple(left+children+(m,) for m in range(1,n+1)
                 for left in sizes(n-m) for children in sizes(m-1))


def valid(structure,w):
    return all(w[i]==max(w[i-x+1:i+1]) for i,x in enumerate(structure))


def move(structure,w):
    if not structure:return w
    j=len(structure)-structure[-1]
    if j:
        u=move(structure[:j],w[:j+1])
        return u[:-1]+move(structure[j:],u[-1:]+w[j+1:])
    x,m=w[0],w[-1]
    if x>m:return w[1:-1]+(x,m)
    v=move(structure[:-1],w[:-1])
    if v[-1]==max(v):return v+(m,)
    return v[:-1]+(m,v[-1])


def forest(n):
    total=0
    strict=0
    for f in sizes(n):
        images=set()
        for w in permutations(range(1,n+2)):
            if not valid(f,w[1:]):continue
            u=move(f,w)
            assert valid(f,u[:-1]) and u not in images and sorted(w)==sorted(u)
            images.add(u)
            total+=1
            for a in range(1,n+2):
                for b in range(a,n+2):
                    x=lis(i for i in w if a<=i<=b)
                    y=lis(i for i in u if a<=i<=b)
                    assert y<=x,(f,w,u,a,b,x,y)
                    strict+=int(y<x)
    print('forest',n,len(sizes(n)),total,strict,sep='\t',flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    print('type\tk_or_size\tx_or_blocks_or_shapes\tfillings\tgaps_by_p_or_strict_intervals')
    for k in range(2,6):residual(k)
    for k in range(2,5):
        for b in range(2,k+3):transition(k,b)
    for n in range(6):forest(n)
