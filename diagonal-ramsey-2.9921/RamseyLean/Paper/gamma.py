"""Fourier certificate for the indicated independent comparisons.
All angles in this file are in radians. No optimization is used.
"""
from pathlib import Path
from flint import arb as A, acb as C, ctx
import numpy as np
ctx.prec=128
root=Path(__file__).resolve().parent
pi=A.pi()
N,h=359,A('.092')
Q=2**23
U=2**30
nc=36
V=A(5)
cuts=(0,55,140,235,285,340,5000)
cmax=A(1)
# In the six two-variable bands the second input has scale at most
# min(1,sqrt(2U)). Use rational upper bounds.
caps=(332,530,686,755,825,1000)
one_n,one_h=1599,A('.145')
one_width=4*(one_n+1)+1
width=4*(N+1)+1
def need(test,*info):
    if not test:
        raise ArithmeticError(info)
def H(c,z):
    if c==0:
        return z*z/2
    return (-c*z-(1-c*z).log())/(c*c)
def nearest(x):
    i=round(float(x))
    need(abs(x-i)<1 and -2**31<i<2**31,x,i)
    return i
def up(x):
    i=int(x.upper().ceil().unique_fmpz())
    need(x.upper()<=i and 0<=i<2**31-4)
    return i
def grids(l,sub):
    lo=A(cuts[l])/1000
    hi=A(cuts[l+1])/1000 if sub else V
    n=round((1.5 if l else 2.4)*float(hi.sqrt()-lo.sqrt())*nc)+(6 if l else 0)
    need(n>0)
    def grid(k):
        if k==0:return A(0),lo
        if k==n:return A(0),hi
        v=A(k)/n
        return (A(0),lo+(hi-lo)*(v**3 if not l else v**(A(8)/5)))
    yield [grid(i) for i in range(n+1)]
    if l:
        q=round(.72*nc)
        need(q>0)
        a=[lo*(A(i)/q)**3 for i in range(1,q)]
        yield [(A(0),lo)]+[(v,lo-v) for v in a]+[(lo,A(0))]
def table(key):
    l,sub,i=key
    if l==-1:
        # One variable, with variance in [0,1].
        need(sub==0 and 0<=i<1000)
        s=A(i)/1000
        nfreq,step=one_n,one_h
        segs=[[(A(0),(A(j)/54)**3) for j in range(55)]]
        cs=[(A(j)/20)**2 for j in range(21)]
    else:
        s=A(i)/50
        nfreq,step=N,h
        segs=list(grids(l,sub))
        cap=caps[l] if sub else 1000
        need(0<cap<=1000)
        if sub:need(cap*cap>=2000*cuts[l+1])
        cs=[A(cap*j)/(1000*nc) for j in range(nc+1)]
    tail=Q/(pi*step*nfreq).sqrt()
    g=(1+s)/2
    vs=sum(segs,[])
    shape=(len(vs),len(cs),nfreq+1)
    R,I,E,M=[np.zeros(shape,dtype=np.int32) for _ in range(4)]
    T=np.zeros((*shape[:2],1),dtype=np.int32)
    adj=[(i,a,b,aa,bb,abs(aa-a),abs(bb-b),b.max(bb))
         for i,((a,b),(aa,bb)) in enumerate(zip(vs,vs[1:]))
         if i+1!=len(segs[0])]
    # The rows describe one or two separate variance segments.
    starts=[i for i,*_ in adj]
    expected=[]
    offset=0
    for segment in segs:
        need(len(segment)>=2)
        expected.extend(range(offset,offset+len(segment)-1))
        offset+=len(segment)
    need(starts==expected and cs[0]==0)
    need(all(c<d for c,d in zip(cs,cs[1:])))
    for k in range(nfreq+1):
        x=step*k
        y=(1-s)*x
        z=C(g,y)
        L=abs(z)
        w=Q*(step/(pi*(x*x+A('.25'))*(1 if k else 2))).sqrt()
        H0=z*z/2
        for j,c in enumerate(cs):
            Hc=H(c,z)
            for i,(a,b) in enumerate(vs):
                u=w*(a*H0+b*Hc).exp()
                R[i,j,k],I[i,j,k]=nearest(u.real),nearest(u.imag)
        for j,(c,d) in enumerate(zip(cs,cs[1:])):
            D=1-d*g
            E0=(D*D+c*c*y*y).sqrt()
            def B(r):
                return (1,1,2,6)[r]*L**(r+2)*(
                    1/((r+2)*D**(r+1))).min(1/E0**(r+1))
            B0,B1,B2,B3=map(B,range(4))
            mid=(c+d)/2
            half=(d-c)/2
            F0=H(mid,z)
            F1=(z*z/(1-mid*z)-2*F0)/mid
            F2=(z**3/(1-mid*z)**2-3*F1)/mid
            B2=B2.min(abs(F2)+half*B3)
            B1=B1.min(abs(F1)+half*B2)
            B0=B0.min(abs(F0)+half*B1)
            # On the fixed-variance segment a+b=L the derivative
            # depends on the difference of the two cumulants.
            diff=(B0+L*L/2).min(abs(F0-H0)+half*B1)
            P0=H0.real
            P=H(d,g)-(1+(d*y/(1-c*g))**2).log()/(2*d*d)
            area=(d-c)**2
            for i,a,b,aa,bb,da,db,m in adj:
                height=(a*P0+b*P).max(aa*P0+bb*P).exp()
                slope=B0 if i<len(segs[0]) else diff
                err=((db*slope)**2+area*(m*B2+(m*B1)**2))/8
                E[i,j,k]=up(w*height*err.min(A(2)))+4
                M[i,j,k]=up(w*height)+4
                if k==nfreq:
                    T[i,j,0]=up(tail*height)
    for v in [E,M,T]:
        cell=v[starts,:-1].copy()
        need(cell.min()>0)
        v[1:]=np.maximum(v[1:],v[:-1])
        v[:,1:]=np.maximum(v[:,1:],v[:,:-1])
        # Check that every frequency bound for every cell is present
        # at all four vertices used for interpolation.
        for di in (0,1):
            rows=np.array(starts)+di
            for dj in (0,1):
                need(np.all(v[rows,dj:dj+len(cs)-1]>=cell))
    return np.concatenate([a.reshape((-1,a.shape[2])) for a in [R,I,E,M,T]],axis=1)
def rotate(x,z,one=False):
    p,step,den=(one_n+1,one_h,1000) if one else (N+1,h,100)
    need(x.dtype==np.int32 and x.shape[1]==4*p+1)
    need(x.min()>=-50*Q and x.max()<=50*Q)
    if z==0:
        return x
    u=x.copy()
    th=[step*k*z/den for k in range(p)]
    a=np.array([nearest(U*t.cos()) for t in th],dtype=np.int64)
    b=np.array([nearest(U*t.sin()) for t in th],dtype=np.int64)
    R,I=x[:,:p],x[:,p:2*p]
    u[:,:p]=(R*a+I*b+U//2)//U
    u[:,p:2*p]=(I*a-R*b+U//2)//U
    need(u.min()>=-101*Q and u.max()<=101*Q)
    return u
def right(y,one=False):
    p=(one_n if one else N)+1
    need(y.dtype==np.int32 and y.shape[1]==4*p+1)
    need(y.min()>=-50*Q and y.max()<=50*Q)
    return np.concatenate([y[:,:2*p],-y[:,3*p:4*p],-y[:,2*p:3*p],-y[:,4*p:]],axis=1)
def absmax(a):
    return np.maximum(a.max(axis=0),-a.min(axis=0)).astype(np.int64)
def bound(i,j,z,m):
    theta=A('.35')
    def term(i,sign):
        s=A(i)/50
        return H(cmax,(1+s)/2+sign*theta*(1-s))
    eps=((V*(term(i,1)+term(j,-1))-theta*z/100).exp()+
         (V*(term(i,-1)+term(j,1))+theta*z/100).exp())/((2*pi*theta/h).exp()-1)
    return A(m)/(Q*Q)-eps
def keys(l,i,j):
    return (l,0,i),(l,int(l<5),j)
def store_key(key,folder):
    return folder/('v_%d_%d_%d.npy'%key)
def generate(key,folder):
    np.save(store_key(key,folder),table(key))
    return key
def entry(l,i,j,z,folder,multiply):
    a,b=keys(l,i,j)
    x=rotate(np.load(store_key(a,folder)),z)
    y=right(np.load(store_key(b,folder)))
    m=multiply(x,y)
    return m,bound(i,j,z,m),len(x)*len(y)

def integer_product(tmp):
    import subprocess
    from ctypes import CDLL, c_int, c_void_p, c_int64
    lib=tmp/'product.so'
    subprocess.run(['c++','-O3','-std=c++17','-fPIC','-shared',str(root/'product.cpp'),'-o',str(lib)],check=True)
    dot=CDLL(str(lib)).min_dot
    dot.argtypes=[c_int,c_int,c_int,c_void_p,c_void_p]
    dot.restype=c_int64
    def run(x,y):
        a,b=np.ascontiguousarray(x),np.ascontiguousarray(y)
        need(a.dtype==np.int32 and b.dtype==np.int32)
        dim=a.shape[1]
        need(dim==b.shape[1] and dim in (width,one_width))
        need(max(len(a),len(b))*dim<2**31)
        need(sum(int(x)*int(y) for x,y in zip(absmax(a),absmax(b)))<2**63)
        return dot(len(a),len(b),dim,a.ctypes.data,b.ctypes.data)
    return run

def zero():
    p=one_n+1
    y=np.zeros((1,one_width),dtype=np.int32)
    for k in range(p):
        x=one_h*k
        w=Q*(one_h/(pi*(x*x+A('.25'))*(1 if k else 2))).sqrt()
        y[0,k]=nearest(w)
        y[0,2*p+k]=1
        y[0,3*p+k]=up(w)
    y[0,-1]=up(Q/(pi*one_h*one_n).sqrt())
    return right(y,one=True)
def single_entry(i,z,folder,multiply):
    x=rotate(np.load(store_key((-1,0,i),folder)),z,one=True)
    m=multiply(x,zero())
    theta=A('.4')
    s=A(i)/1000
    a=theta*z/1000
    eps=sum((H(A(1),(1+s)/2+r*theta*(1-s))-r*a).exp()
            for r in (-1,1))/((2*pi*theta/one_h).exp()-1)
    return m,(A(m)/(Q*Q)-eps)*(A(z)/2000).exp(),len(x)
def verify(workers=4):
    from tempfile import TemporaryDirectory
    from concurrent.futures import ProcessPoolExecutor
    from functools import partial
    rows=[tuple(map(int,s.split())) for s in (root/'minima.txt').read_text().splitlines()]
    singles=[tuple(map(int,s.split())) for s in (root/'single.txt').read_text().splitlines()]
    inputs=set()
    for i,z,v,m in singles:
        need(0<=i<1000 and v>0)
        inputs.add((-1,0,i))
    for l,i,j,z,v,m in rows:
        need(0<=l<=5 and 0<=i<50 and 0<=j<50)
        inputs.update(keys(l,i,j))
    with TemporaryDirectory() as tmp:
        folder=Path(tmp)
        with ProcessPoolExecutor(workers) as pool:
            values=list(pool.map(partial(generate,folder=folder),sorted(inputs)))
            need(set(values)==inputs)
        print('Fourier vector tables',len(inputs),flush=True)
        multiply=integer_product(folder)
        total=0
        for l,i,j,z,v,m in rows:
            got,r,pairs=entry(l,i,j,z,folder,multiply)
            need(m==got and r>A(v)/10**8,l,i,j,z,m,got,r)
            total+=pairs
        print('Minima reproduced',len(rows),'vertex pairs',total,flush=True)
        count=0
        for i,z,v,m in singles:
            got,r,size=single_entry(i,z,folder,multiply)
            need(m==got and r>A(v)/10**8,i,z,m,got,r)
            count+=size
        print('Single-variable minima',len(singles),'vertices',count,flush=True)
if __name__=='__main__':
    verify()
