"""Independent validation at the first two candidate lengths for flags."""
import sys
from pathlib import Path
from compare import execute,cases
from check_bounds import cases as plateaux
from early import early
from bounds import opening
from predict import parse


def tests():
    for name in ['flags','platforms']:yield from cases(name)
    yield from plateaux()
    for s in ['0','00','01','10','000','001','011','012','021','101','100','0000','0011','0111','000,012','01,00','011,00','000,011,012','012,01','001,01']:
        for base in [[3]*3,[1,4,4,4],[1,2,4],[],[2,4]]:
            for B in [5,6]:
                for x in [0,2]:
                    flag=base+[B]*10
                    k=2
                    L=opening(parse(s),flag,k+1)
                    if L is None or L>7:continue
                    if x:flag=flag[:L+2]+[B+x]*k
                    yield s,k,flag


def write(c):
    return ','.join(f'{i}:{v}' for i,v in c.items()) or '-'


def check(exe):
    print('prefix\tk\tflag\tL\tn\tnested\tmixed\tadjacent\tE')
    seen=set()
    for s,k,flag in tests():
        L=opening(parse(s),flag,k+1)
        if L is None:continue
        n=L+k+2
        if n>len(flag) or (n>11 and max(flag)>6):continue
        flag=flag[:n]
        ident=(s,k,tuple(flag))
        if ident in seen:continue
        seen.add(ident)
        z=early(s,k,flag)
        rows=execute(exe,s,k,n,flag)
        a=next((r for r in rows if r['histDminusI']),None)
        assert (a['n'] if a else None)==z['n'] and (a['histDminusI'] if a else {})==z['E'],(s,k,flag,z,a)
        print(s,k,','.join(map(str,flag)),L,z['n'] or '-',
              *(write(z.get(key,{})) for key in ['nested','mix','adjacent','E']),sep='\t',flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    check(Path(sys.argv[1]).resolve())
