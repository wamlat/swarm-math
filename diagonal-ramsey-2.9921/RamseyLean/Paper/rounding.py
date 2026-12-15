"""Check the analytic price inputs after integer rounding for the Lean table.
Run after check.py. This reads the actual rounded declarations and cover.txt.
It deliberately uses no formula from the decimal witness generator.
"""
from pathlib import Path
import re
from fractions import Fraction as Q
from cover import R, rb, need, J, f, check_scalar, margin, stats
here=Path(__file__).resolve().parent
folder=here.parent/'Subthree'
S=10**12
def val(n):return R(n)/S
data=iter((here/'cover.txt').read_text().splitlines())
def read():return list(map(Q,next(data).split()))
F=[int(read()[0]*S) for _ in range(198)]
src=(folder/'Profile.lean').read_text()
need(list(map(int,re.findall(r'\d+',src.split('def ordinates : List ℕ := [')[1].split(']')[0])))==F[1:])
need(str(F[0])+' / 10^12' in src)
blocks={}
for path in sorted((folder/'Table').glob('Rows*.lean')):
    for line in path.read_text().splitlines():
        if not line.startswith('def block'): continue
        header,expr=line.split(' := ')
        i=int(header.split('block')[1].split()[0])
        nums=list(map(int,re.findall(r'\d+',expr)))
        need(i==nums[0] and i not in blocks)
        blocks[i]=nums[1:]
need(sorted(blocks)==list(range(4,200)))
singles=[]
for row in (here/'single.txt').read_text().splitlines():
    s,z,V,_=map(int,row.split())
    singles.append((R(s)/1000,R(z)/1000,R(V)/10**8))
def solo(wit,old):
    d,W,u,P,q,A,B,C,E=wit
    need(u==0 and E==0)
    p,w=val(P),val(W)
    r=rb(old[1])
    cost=rb(old[-1])/10**10
    if len(old)==5:
        s,z,V=singles[int(old[3])]
        xi=r
        need(Q(P*W,S**2)>=1-Q(P,S),'variance',old)
    else:
        g=rb(old[0]*(old[2]-1))
        s=g/(1+g)
        xi=r*(1+g)/(g+r)
        a0=-r/g
        a1=(1-r)/g
        V=a0.exp()*(1-a0)
        z=a0-s*a1-s.log()
    need(w>0 and 0<p<1 and 0<s<1 and 0<xi<1 and V>0)
    check_scalar(p,s,cost)
    alpha=R(85)/100*(1-xi)
    beta=1-alpha
    gap=alpha*(J(p,s)-cost)/w
    a=R(26)/100
    t=a/f(a)
    v=R(51)/50*xi/(1-xi)*(gap.exp()-1)
    need(gap>0 and 0<v<1)
    m=-(1-v).log()
    lim=((gap+t*alpha*s*m).exp()-1)*(1+t*(1-beta*s))
    lim=lim.max(beta*(f(a/beta)-f(s*a))/f(a)-1)
    margin('rounded scalar',1-(1-xi)*(-m).exp()-xi*(lim*m).exp().max(gap.exp()))
    price1=-p.log()-w*((1-xi)*V).log()
    price2=J(p,s)-w*gap+w*z-w*(xi*V).log()
    margin('rounded single red',val(A)-price1)
    margin('rounded single blue',val(C)-price2)
count=boxes=0
for i in range(4,200):
    vals=iter(blocks[i])
    def pop(k):return [next(vals) for _ in range(k)]
    hdr=read()
    one=pop(9)
    solo(one,hdr if i<72 else hdr[:3]+hdr[7:8])
    count+=1
    if i<72:pop(1)
    else:
        other=pop(9)
        solo(other,hdr[3:6]+hdr[8:9])
        count+=1
        l=1-hdr[3]
        for _ in range(int(hdr[6])):
            right,a,b,D1,D2=read()
            stop,W,U=pop(3)
            w,u=val(W),val(U)
            need(0<Q(S,W)<=a and 0<Q(U,W)<=b)
            for d in [l,right]:
                p,q,A,B,C,E=pop(6)
                need(Q(p,S)>=l-Q(1,10**9) and Q(q,S)>=1-right-Q(1,10**9))
                margin('rounded joint red',val(A)+val(p).log()+w*rb(D1).log())
                margin('rounded joint blue',val(C)+u*val(q).log()+w*rb(D2).log())
            l=right
            boxes+=1
            for _ in range(12):read()
    need(next(vals,None) is None)
need(next(data,None) is None and (count,boxes)==(324,903))
print('Rounded table verified against price inputs.',count,'single rows and',boxes,'pairs of joint endpoints.')
for k,v in stats.items():print('minimum',k,v)
