"""Independent decimal cross-check of the price tests and the descent.

Uses just the standard library and four tables, no code from the interval
checker. This deliberately uses ordinary high-precision rounding. It is a
diagnostic for the formulae and indexing, not an additional interval proof.
Run without python -O to retain all assertions.
"""
from decimal import Decimal as D, getcontext
from pathlib import Path
from functools import lru_cache
import sys
assert __debug__
getcontext().prec=48
base=Path(__file__).resolve().parent
if len(sys.argv)>1:
    base=Path(sys.argv[1])
data=(base/'cover.txt').read_text().splitlines()
normal=[list(map(int,row.split()))for row in (base/'normal.txt').read_text().splitlines()]
minima=[list(map(int,row.split()))for row in (base/'minima.txt').read_text().splitlines()]
grid=[12,18,22,25,27,29,31,33,34,35,36,37,38,39,40,42,44,46,48,50]
singles=[list(map(int,row.split()))for row in (base/'single.txt').read_text().splitlines()]
profile={}
for idx,x in zip([0,*range(4,201)],data[:198],strict=True):
    profile[idx]=profile[400-idx]=D(x)
assert profile[200]==D('0.547979446') and min(profile.values())>0
eta=D('1e-8')
assert profile[0]-eta>-D('0.99').ln() and profile[4]-eta>-D('.99')*D('.99').ln()-D('.01')*D('.01').ln()
knots=[(D(i)/(400-i),D(400)*x/(400-i))for i,x in profile.items() if i<400]
def envelope(mu,A):
    assert A>mu*profile[0]
    return max(mu*y-A*z for z,y in knots)
stats={}
def positive(label,d,loc):
    assert d>0,(label,loc,d)
    if label not in stats or stats[label][0]>d:
        stats[label]=d,loc
def descent(index,x,y,total,loc):
    for i in (index-1,index):
        positive('descent',profile[i]-(x+(y-x)*i/400)/total,(loc,i))
def onetest(index,vec,reverse,line):
    vec,k0=vec[:-1],vec[-1]
    assert int(k0)==k0>0
    if len(vec)==4:
        p,r,w,k=vec
        assert 0<=int(k)==k<len(singles) and 0<r<1 and 0<p<1
        assert w>0 and 1/p<=1+w
        i,z,v,_=singles[int(k)]
        s,Z,V=D(i)/1000,D(z)/1000,D(v)/100000000
        assert 0<s<1 and V>0
        xi=r
        A=(1/p).ln()+w*((1/(1-r)).ln()-V.ln())
        C=j(p,s)+w*(Z-r.ln()-V.ln())
    else:
        p,r,h=vec
        assert 0<r<1 and 0<p<1 and h>1
        s=1-1/(1-p+p*h)
        xi=r/(r+(1-r)*s)
        z=(1-p)*h.ln()
        w=p*(h-1)*z/(1-r)
        A=(1/p).ln()+w*((1/(1-r)).ln()+r/(p*(h-1)))
        C=w*(1/r).ln()+p*h.ln()-(1-p+p*h).ln()
    beta=D('.15')+D('.85')*xi
    rebate=(1-beta)*(j(p,s)-k0/D(10**10))
    assert 0<xi<1 and 0<beta<1 and 0<s<1 and rebate>0
    a=D('.26')
    m=-(1-D('1.02')*((rebate/w).exp()-1)*xi/(1-xi)).ln()
    high=(1+a*(1-beta*s)/f(a))*((rebate/w+a*m*(1-beta)*s/f(a)).exp()-1)
    low=beta*(f(a/beta)-f(s*a))/f(a)-1
    for tag,v in [('scalar large mass',rebate/w),('scalar small mass',max(low,high)*m)]:
        positive(tag,(1-xi)*(1-(-m).exp())-xi*(v.exp()-1),line)
    C-=rebate
    assert C>0
    prices=[A,C+envelope(1,A)]
    descent(index,*prices[::(-1 if reverse else 1)],1+w,line)
    if index<=72:
        positive('degree',profile[index]+(400-index)*(profile[index]-profile[index-1])+(1-p).ln(),line)
    return p
@lru_cache(None)
def j(p,t):
    a=p+(1-p)*t
    return a*(a/p).ln()+(1-a)*((1-a)/(1-p)).ln()
def f(x):
    return x.exp()-x-1
def coeff(ind,endpoint):
    return D(normal[ind][sum(g<endpoint for g in grid)])/100000000
def interpolate(pos,pair,band):
    k,a1,r1,a2,r2,A,m=data[pos].split()
    band2,i1,i2,rot,V,_=minima[int(k)]
    assert band==band2
    A,m=D(A),D(m)
    assert A>0 and m>0
    price=[]
    for c,(other,basis,sgn) in enumerate([(1,(i2,a1,r1),-1),(0,(i1,a2,r2),1)]):
        i,h,k=int(basis[0]),D(basis[1]),int(basis[2])
        assert 0<h<100 and 0<=i*2<=k<=50 and h*k<=i*200
        b=1-D(h)/100
        t=D(i)/50
        r=D(k)/100
        v=(200*i-h*k)/(D(100)*(100-h))
        q=t-(1-b)*r
        d,weight,_,density=pair[other]
        common=pair[c][2].ln()+sgn*D(rot)/200
        lo=common+weight*(b*j(density,v)+(1-b)*coeff(d,k)*r*r)
        hi=common+weight*j(density,t)
        assert lo<=hi
        price.append((lo,hi,b,t,v,q))
    cap=A/(1-max(t-q for _,_,_,t,_,q in price))
    lower=sum(l.exp() for l,*_ in price)
    positive('exponential minimum',D(V)/100000000-lower,pos+1)
    bounds=[]
    for c in (0,1):
        lo,hi,b,t,v,q=price[c]
        ol,oh,_,ot,_,_=price[1-c]
        y=((hi-lo+m*(t-q)*A/f(A)).exp()-1)*(1+(1-q)*A/f(A))
        z=b*(f(cap/b)-f(v*cap))/f(cap)-1
        p=max(y,z)
        positive('small jumps',lower-(lo+p*m).exp()-(ol-m).exp(),(pos+1,c))
        positive('large mass',lower-(hi-m).exp()-oh.exp(),(pos+1,c))
        lhs=(1-b+q*(1-v*ot))/(1+p)
        rhs=(t-q)*(((1+(1-b)*t/b)*cap).exp()-1)/((1+p)*cap)
        bounds.append((lhs,rhs))
    for c in (0,1):
        positive('slope',bounds[c][0]-bounds[1-c][1],(pos+1,c))

at=198
boxes=0
for i in range(5,201):
    vec=list(map(D,data[at].split()))
    at+=1
    red=onetest(i,vec if i<=72 else vec[:3]+[vec[7]],False,at)
    if i<=72:
        assert len(vec) in (4,5)
        continue
    left=1-onetest(i,vec[3:6]+[vec[8]],True,at)
    assert len(vec)==9 and vec[6]==int(vec[6])>=0
    for _ in range(int(vec[6])):
        right,u,v,a,b=map(D,data[at].split())
        assert 0<left<right<1 and min(u,v,a,b)>0
        for deg in (left,right):
            x=u*(1/deg).ln()-a.ln()
            y=v*(1/(1-deg)).ln()-b.ln()
            descent(i,x+envelope(v,y),y+envelope(u,x),1+u+v,at+1)
        ds=[max(k for k in range(1001) if k<D(1000)*val)for val in (left,1-right)]
        pair=[(ds[0],u,a,left-D('1e-9')),(ds[1],v,b,1-right-D('1e-9'))]
        for d,weight,_,density in pair:
            assert 0<d<=1000*density
            assert 201<=d<=800
            positive('variance',5-2*weight*coeff(d,12),at+1)
        for band in range(6):
            interpolate(at+1+2*band,pair,band)
            interpolate(at+2+2*band,pair[::-1],band)
        boxes+=1
        left=right
        at+=13
    assert left>=red
assert at==len(data) and boxes==903
print('Profile rate', (2*profile[200]).exp())
print('Degree intervals',boxes,'tests',12*boxes)
for name,(d,pos) in stats.items():
    print(name,d,'at',pos)

