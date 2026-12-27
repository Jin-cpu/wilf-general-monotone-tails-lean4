"""Direct comparison of the two competing lengths on finite flags."""
import sys
from pathlib import Path
from compare import execute
from bounds import thresholds


def cases():
    # A growth immediately after, simultaneous with, or later than a
    # transition. Also plateaux that end before either type of witness.
    for s,k,B,n in [
      ('0',3,7,8), ('0',3,8,8), ('0',4,8,9), ('0',4,9,9),
      ('01',3,8,10),('10',3,8,9),('00',3,7,10),
      ('00,10',3,8,9),('01,10',3,8,9),('0,01',3,7,8),
      ('0',3,6,10),('00',3,6,11), ('01',3,7,10),('0',3,5,11)]:
        for x in [0,1,2]:
            if x==2 and (s,k,B) in [('01',3,8),('0',4,9)]:continue
            yield s,k,[B]*(n-x)+[B+1]*x
    for s,k,base,B,n in [
        ('0',3,[1,5,5],8,11),
        ('0',3,[1,5],8,10),
        ('0',3,[5,6],7,9),
        ('0',3,[2,6,6],8,10),
        ('01,10',3,[2,5,6],8,10),
        ('00,01',3,[1,4,6],8,11),
        ('0',3,[2,4,5,6],8,11),
        ('00',3,[1,6],8,11),
        ('0',3,[5],8,9),
        ('0',3,[1,6],7,11),
        ('0',3,[1,6],6,11),
        ('0',2,[3,4],5,10)]:
        for x in [0,2,3]:
            yield s,k,base+[B]*(n-len(base)-x)+[B+2]*x


def compare(exe,s,k,flag):
    test=thresholds(s,k,flag)
    rows=execute(exe,s,k,len(flag),flag)
    for key,name in enumerate(['first_ordinary','first_moment']):
        t=next((r['n'] for r in rows if r['gap'+str(key)]),None)
        assert t==test[name],(s,k,flag,t,test,key)
        if t:assert rows[t]['gap'+str(key)]>0
    side=test['T']
    if side and side!=test['time']:assert test['Tgap']==rows[side]['gap0'],(s,k,flag,rows[side],test)
    if side and side==test['time']:assert test['Tgap']<rows[side]['gap0'],(s,k,flag,rows[side],test)
    x=test['first_ordinary']
    y=test['first_moment']
    print(s,k,','.join(map(str,flag)),*(test[name] or '-' for name in ['L','J','T','Tgap','first_ordinary']),
          rows[x]['gap0'] if x else 0,y or '-',rows[y]['gap1'] if y else 0,
          test['states'],sep='\t',flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O.')
    exe=Path(sys.argv[1]).resolve()
    print('prefix\tk\tflag\tL\tJ\tT\tTgap\tordinary\tgap0\tmoment\tgap1\ttransition_states')
    for i,(s,k,flag) in enumerate(cases()):
        if len(sys.argv)==4 and not int(sys.argv[2])<=i<int(sys.argv[3]):continue
        compare(exe,s,k,flag)
