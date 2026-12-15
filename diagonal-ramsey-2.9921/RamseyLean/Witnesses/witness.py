"""Create integer witnesses. Their correctness is established separately in Lean."""
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from bisect import bisect_left
from math import log, ceil, factorial, exp
import re, os

ROOT=Path(os.environ['RAMSEY_TEMP_DIR'])
PAPER=Path(__file__).resolve().parent.parent/'Paper'
SRC=ROOT/'Subthree' 
S=10**12
T=10**16
def units(n):
    if not isinstance(n,int):
        assert n.denominator==1,n
        n=int(n)
    return Q(n,S)
def index(n):
    v=n*S
    assert v.denominator==1, n
    return int(v)
def pack(*a):
    tot=0
    for x in reversed(a):
        y=index(x)
        assert 0<=y<T, y
        tot=T*tot+y
    return tot
def up(v):return units(v*S//1+1)
def coarse(v):return units(ceil(v*S)+6)
DEN=1220496076800*(8*S)**14
coef=[1220496076800//factorial(i)*(8*S)**(14-i) for i in range(14)]
@lru_cache(None)
def poly(l):
    p=0
    for k in reversed(coef): p=p*l+k
    return p
DIV=DEN**8
@lru_cache(None)
def lo(x):
    return units(S*poly(x*S//1)**8//DIV)
@lru_cache(None)
def hi(x):
    l=x*S//1+1
    assert l<=8*S
    return units(S*(poly(l)+15*l**14)**8//DIV+1)
def flo(x):return max(0,lo(x)-1-x)
def fhi(x):return max(0,hi(x)-1-x)
def shift(x):return hi(max(x,0))/lo(max(-x,0))
def limits(p,t):
    if not t:return (Q(0),Q(0)),Q(0)
    z=1+t*(1-p)/p
    u=coarse(log(z))
    l=max(Q(0),units(int(-log(1-t)*S)-6))
    assert z<=lo(u) and (1-t)*hi(l)<=1,(p,t,u,l)
    return (u,l),max(0,(p+(1-p)*t)*u-(1-p)*(1-t)*l)
def tables(name):
    return [list(map(int,row.split())) for row in (PAPER/(name+'.txt')).read_text().splitlines()]
pair=tables('minima')
solo=tables('single')
norm=tables('normal')
steps=[12,18,22,25,27,29,31,33,34,35,36,37,38,39,40,42,44,46,48,50]

def branch(t,r,beta,D,p,mu,K):
    v=(t-(1-beta)*r)/beta
    q=beta*v
    assert 0<=v<=t<1 and 0<beta<=1 and r<1
    lv,fv=limits(p,v)
    lt,ft=limits(p,t)
    main=up(D*hi(mu*(beta*fv+(1-beta)*K)))
    full=up(D*hi(mu*ft))
    return t,r,v,q,beta,main,full,lv,lt,K
def control(c,m,H,rho,dual):
    t,r,v,q,beta,main,full,lv,lt,K=c
    C=up(max(0,full*hi((t-q)*rho*m)/main-1))
    p=up(max(C*(1+rho*(1-q)),beta*(fhi(H/beta)-flo(v*H))/flo(H)-1))
    raw=[beta,C,p,main,full,*lv,*lt,K]
    if dual:raw.append(r)
    x=pack(*raw)
    return x,p
def check(a,p,b,q,H):
    t,_,v,_,bt=a[:5]
    s,_,w,_,bs=b[:5]
    up=((1-bt)*t+bt*(t-v))*(hi(H+(1-bt)*t*H/bt)-1)/H/(1+p)
    dn=(1-bs+bs*(1-w*t)*w)/(1+q)
    assert up<=dn, (float(up-dn),a,b)

def multi(row,j,x,y):
    i,h,k,g,w,A,m=row
    band,l,f,n,V,_=pair[int(i)]
    i=int(i)
    def calc(t,alpha,r,z,c,d):
        p,mu,D,_=c
        q,u,E,b=d
        fee=Q(norm[b][bisect_left(steps,r)],10**8)
        return branch(Q(t,50),r/100,1-alpha/100,D*shift(z),q,u,fee*(r/100)**2)
    if j==0:x,y=y,x
    a=calc(f,h,k,Q(-n,200),x,y)
    b=calc(l,g,w,Q(n,200),y,x)
    if j==0:a,b=b,a
    H=up(A/(1-max(a[0]-a[3],b[0]-b[3])))
    rho=up(A/flo(A))
    u,p=control(a,m,H,rho,True)
    v,q=control(b,m,H,rho,True)
    check(a,p,b,q,H)
    check(b,q,a,p,H)
    P,R=a[5:7]
    B,F=b[5:7]
    assert max(R/lo(m)+F,R+F/lo(m),P*hi(p*m)+B/lo(m),P/lo(m)+B*hi(q*m))<=P+B<=Q(V,10**8)
    return f'⟨{i},{pack(A,H,rho,m)},{u},{v}⟩'

def getblocks():
    blocks={}
    for path in (SRC/'Table').glob('Rows*.lean'):
        for line in path.read_text().splitlines():
            if line.startswith('def block'):
                nums=list(map(int,re.findall(r'\d+',line.split(' := ')[1])))
                blocks[nums[0]]=nums[1:]
    return blocks
def readrows():
    it=iter((PAPER/'cover.txt').read_text().splitlines()[198:])
    def read():return list(map(Q,next(it).split()))
    blocks=getblocks()
    for i in range(4,200):
        data=iter(blocks[i])
        def pop(n):return [next(data) for _ in range(n)]
        head=read()
        if i<72:
            yield i,[(pop(9),head)],[]
            pop(1)
        else:
            outer=[(pop(9),head[:3]+head[7:8]),(pop(9),head[3:6]+head[8:9])]
            l=1-head[3]
            joint=[]
            for m in range(int(head[6])):
                y,a,b,d,e=read()
                w=pop(15)
                stop,W,U,p1,q1,_,_,_,_,p2,q2,_,_,_,_=w
                x=(units(min(p1,p2)),Q(S,W),d,ceil(l*1000)-1)
                z=(units(min(q1,q2)),Q(U,W),e,ceil((1-y)*1000)-1)
                assert 1000*x[0]>=x[3] and 1000*z[0]>=z[3]
                joint.append((w,x,z,[read() for _ in range(12)]))
                l=y
            yield i,outer,joint
        assert next(data,None)==None
    assert next(it,None)==None
