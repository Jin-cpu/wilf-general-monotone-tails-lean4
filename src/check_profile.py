"""Validate threshold profiles independently of greedy overlap and cut counts."""
from pathlib import Path
from itertools import combinations,combinations_with_replacement,product
from collections import Counter
import sys
from math import comb
from predict import clean,clean_words,red,matches,parse
from profile import profile,ordinary
from bounds import opening
from compare import execute


def direct_table(pats,depth,limit,first):
    """Exhaust reduced words and individual cuts. Count every gap between
    two consecutive levels that can receive the new letter at the cut."""
    data=Counter()
    for n in range(2,depth+1):
        width=min(n,limit if n<=limit else first-1)
        if width<2:continue
        for v in clean_words([width]*n):
            d=1+max(v)
            if len(set(v))!=d:continue
            h=-1
            heights=[]
            events=list(matches(v,pats))
            for j in range(n):
                h=max([h]+[x for a,x in events if a[-1]==j])
                heights.append(h)
            if heights[-1]<=0:continue
            if heights[-2]<0 or heights[-1]<=heights[-2]:continue
            if len({x for x in heights[:-1] if x>=0})!=1:continue
            # Count all cuts and all choices for the new level z, directly.
            nt=0
            for i in range(1,n):
                if heights[i-1]<0:continue
                for j in range(d-1):
                    if heights[i-1]<=j<heights[-1]:nt+=1
            if nt:
                data[d,n,'rows']+=1
                data[d,n,'weight']+=nt
    return data


def check_tables():
    examples=['0','01','10','00','001','011','012','021','101','110','102',
              '0231','1032','0321','021,012','00,01','01,10','000']
    for s in examples:
        pats=parse(s)
        table=profile(s)
        nlimit=max(l for l,t,c in table.values())
        assert nlimit<=6
        raw=direct_table(pats,2*max(map(len,pats)),nlimit,min(table))
        brute={}
        best=2*max(map(len,pats))
        for d in range(1,nlimit+1):
            n=next((j for j in range(1,best+1) if raw[d,j,'rows']),None)
            if n is not None:
                brute[d]=(n,raw[d,n,'rows'],raw[d,n,'weight'])
                best=n
        assert table==brute,(s,table,brute)
        for d,(n,r,c) in sorted(brute.items()):
            print('profile',s,d,n,r,c,sep='\t',flush=True)


def check_packing():
    # All prefixes of length at most three, simultaneous free-supply sizes.
    pats=[p for m in range(1,4) for p in product(range(m),repeat=m) if red(p)==p and clean(p)]
    fsets=[(p,) for p in pats]+[parse(s) for s in ['0,10','01,00','110,102','021,10']]
    num=0
    for flag in combinations_with_replacement(range(1,7),5):
        brute={}
        for l in range(1,6):
            for u in clean_words(flag[:l]):
                used=set(u)
                for r in range(1,min(3,l)+1):
                    for a in combinations(u,r):
                        low=min(a)
                        available=low-sum(x<low for x in used)
                        if available<1:continue
                        p=red(a)
                        for f in [(p,)]+[g for g in fsets[-4:] if p in g]:
                            for j in range(1,available+1):brute.setdefault((f,j),l)
        for f in fsets:
            for j in range(1,5):
                l=opening(f,flag,j)
                assert l==brute.get((f,j)),(f,j,flag,l,brute.get((f,j)))
                num+=1
    print('packed','all',num,'-','-','-',sep='\t',flush=True)


def check_hosts(exe):
    for s,k,b in [('0',3,7),('0',3,8),('0',4,8),('00',3,7),
                  ('01',3,8),('10',3,8),('00,01',3,7),('00,01',3,8),('01,10',3,8)]:
        n,g=ordinary(s,k,b)
        rows=execute(exe,s,k,n,[b]*n)
        assert rows[-1]['gap0']==g and g>0
        assert all(r['gap0']==0 for r in rows[:-1]) and all(r['gap1']==0 for r in rows)
        print('words',s,k,b,n,g,sep='\t',flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    print('type\tprefix\td_or_k_or_checks\tlength_or_bound\trows_or_first\tcut_gap_weight_or_gap')
    check_tables()
    check_packing()
    check_hosts(Path(sys.argv[1]).resolve())
