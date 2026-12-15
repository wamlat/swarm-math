"""Generate and screen small rank witness integers using the manuscript data."""
from pathlib import Path
import sys,os,math
from collections import defaultdict
from functools import lru_cache
os.environ['RAMSEY_TEMP_DIR']='project'
sys.path.insert(0,'project/Witnesses')
from witness import bisect_left, steps, norm, readrows, units, Q, solo
book=defaultdict(dict)
def request(site,t):
    i=site[3]
    j=bisect_left(steps,t)
    assert norm[i][j]>0
    book[i][steps[j]]=norm[i][j]
for i,o,b in readrows():
    for w,x,y,rr in b:
        request(x,12)
        request(y,12)
        for k,v in enumerate(rr):
            a,c=(x,y) if k%2==0 else (y,x)
            request(c,v[2])
            request(a,v[4])
from scipy.special import gammaincinv
import numpy as np
groups={i:[(Q(i,1000),Q(j,100),Q(k,10**8)*Q(j,100)**2) for j,k in row.items()] for i,row in book.items()}
count=1000
for i, outer, _ in readrows():
    for w,r in outer:
        p=units(w[3])
        if len(r)==4:
            g=r[0]*(r[2]-1)
            t=g/(1+g)
        else:
            t=Q(solo[int(r[3])][0],1000)
        groups[count]=[(p,t,r[-1]/10**10)]
        count+=1
assert count==1324
E=10**24
D=4*E
A=10**12
D0=10**17
X0=10**15
C0=10**35
assert C0==D0*X0*1000
den=math.factorial(12)*D**12
coefs=[math.factorial(12)//math.factorial(j)*D**(12-j) for j in range(12,-1,-1)]
def poly(x):
    a=0
    for b in coefs:a=x*a+b
    return a
def fits(x,y):return x<E and E*den**4 <= (E-x)*poly(x+y)**4
def check(row,b,u,v):
    return all(fits(t.numerator*b//t.denominator+1,E*k.numerator*u//(k.denominator*v)) for p,t,k in row)
def raiseLo(x):return x**32//E**31
def expLo(x):return raiseLo(raiseLo(E*poly(x//256)//den))
@lru_cache(None)
def factor(m):
    if m==1:return 1570796326794896619230000
    if m==0:return E
    return m*m*factor(m-2)
def sweep(x,m,n,upper):
    top=2*E if upper else 0
    for j in range(n,0,-1):
        top=E+x*top//(E*(m+2*j))+int(upper)
    return top
def candidate(row,m,x):
    p=row[0][0]
    M=m*E
    k=expLo(x)*factor(m)
    assert k>0
    den0=E**m*k
    num0=x**m
    n0=max(4,(2*x-E*m+2*E-1)//(2*E))
    for n in range(n0,151,6):
        assert 2*x<=E*(m+2*n)
        r=sweep(x,m,n,x>M)
        a=max(0,E*M+r*(x-M))*p.denominator
        rmin=math.isqrt(num0*(E*a)**2//den0)+1
        b=(rmin+E*(M-x)*p.numerator-1)//(M*p.numerator)+1
        b=max(1,(b+10**9-1)//10**9)*10**9
        if not check(row,b,2,m): continue
        assert b*M+E*x>=E*M
        assert num0*(E*a)**2<=den0*((b*M+E*(x-M))*p.numerator)**2
        return n,b
    raise ValueError((row,m,x,n,b))
def mk(index):
    row=groups[index]
    p=row[0][0]
    raw=np.rint(2*gammaincinv(np.arange(1,128)/2,float(p))*A)
    acc=0
    ns=[]
    for m in range(1,128):
        x0=int(raw[m-1])
        x=x0*A
        n,b=candidate(row,m,x)
        b0=b//10**9
        assert 0<x0<X0 and 0<b0<D0 and 0<n<1000
        acc+=(x0+X0*(b0+D0*n))*C0**(m-1)
        ns.append(n)
    return acc,sum(ns),max(ns)
if __name__=='__main__':
    sys.set_int_max_str_digits(0)
    import time
    start=time.monotonic()
    ids=list(map(int,sys.argv[1:])) or sorted(groups)
    Path('wdata').mkdir(exist_ok=True)
    for j,i in enumerate(ids):
        w,n,b=mk(i)
        Path('wdata',str(i)).write_text(str(w))
        if j%25==0 or len(ids)<10: print(i,len(groups[i]),n,b,round(time.monotonic()-start,1),flush=True)
    print('complete',len(ids),round(time.monotonic()-start,1))
