"""Quick numerical cross-check of the regular costs and Fourier bounds.

Run python3 -B diagnostics.py with NumPy and assertions enabled.
No imports from the interval verifier. Ordinary rounding can vary across systems.
Use check.py for the directed bounds.
"""
from pathlib import Path
from statistics import NormalDist
from functools import lru_cache
import math
import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
root=Path(__file__).resolve().parent

# Section 55
def prices():
    single_rates=[int(row.split()[0])/1000 for row in (root/'single.txt').read_text().splitlines()]
    orig=iter((root/'cover.txt').read_text().splitlines()[198:])
    for i in range(5,201):
        r=next(orig).split()
        for j in ((0,) if i<=72 else (0,1)):
            p,_,h=map(float,r[3*j:3*j+3])
            s=single_rates[int(r[3])] if len(r)==5 else (p*h-p)/(1-p+p*h)
            yield p,s,int(r[-1] if i<=72 else r[7+j])/1.e10
        if i>72:
            for _ in range(13*int(r[6])):next(orig)
    assert next(orig,None) is None

def quantile_bounds(p):
    """Compute all candidates in parallel, evaluating the gamma CDF by a positive series."""
    d=NormalDist()
    z=np.array([d.inv_cdf(q) for q in p])[:,None]
    p=p[:,None]
    nu=np.arange(1,128)/2
    a=nu**(-.5)
    scale=np.array([math.gamma(g+1) for g in nu])
    y=nu*(1-a*a/9+z*a/3)**3
    for _ in range(5):
        assert np.all(y>0)
        term=y**nu*np.exp(-y)/scale
        # P(nu,y)=term * (1+y/(nu+1)+y^2/((nu+1)(nu+2))+...)
        f=np.ones_like(term)
        for j in range(200,0,-1):f=1+f*y/(nu+j)
        diff=f*term-p
        b=(term+diff*(y/nu-1))/p
        y-=y*diff/(term*nu)
    v=np.arange(1,129)/1024
    u=v-1/1024
    r=z*z/24-1/9
    upper=v*np.exp(-z*z/2)/(math.sqrt(2*math.pi)*p)*(1+np.maximum(z*v,z*u)/3+np.maximum(r*v*v,r*u*u))
    return np.r_[a,v],np.c_[b,upper]

def entropy():
    singles=np.array(list(prices()))
    ps=np.r_[np.arange(201,801)/1000,singles[:,0]]
    a,b=quantile_bounds(ps)
    assert len(singles)==324 and b.shape==(924,255)
    def rate(x):
        assert np.min(x)>0 and np.max(x)<1
        return (-np.log1p(-x)-x)/(a*a)
    steps=np.array([12,18,22,25,27,29,31,33,34,35,36,37,38,39,40,42,44,46,48,50])/100
    table=np.loadtxt(root/'normal.txt',dtype=int)
    trial=np.array([np.max(rate(b[:600]*s),axis=1)/s**2 for s in steps]).T
    assert table.shape==(1001,20) and np.all(table[:201]==0) and np.all(table[801:]==0)
    comparison=table[201:801]-np.ceil(trial*1.e8)
    gap=singles[:,2]-np.max(rate(b[600:]*singles[:,1,None]),axis=1)
    print('Number of differing costs',np.count_nonzero(comparison),'of',trial.size)
    print('Smallest one-column slack %.10g for %d checks'%(np.min(gap),len(gap)))
    assert np.all(comparison==0) and np.min(gap)>0

# Section 57. Integer scales for the samples and phase rotations.
B=8388608
A=1073741824


def grid(single):
    h,n=(.145,1599) if single else (.092,359)
    x=h*np.arange(n+1)
    rho=(h/np.pi)/(.25+x**2)
    rho[0]*=.5
    return x,B*np.sqrt(rho),B/np.sqrt(np.pi*x[-1])


def cost(z,c):
    with np.errstate(divide='ignore',invalid='ignore'):
        out=-(np.log1p(-z*c)+z*c)/c**2
        return np.where(c==0,z*z/2,out)


def spread(cell):
    """Extend each cell bound to all four corners by taking maxima."""
    z=np.zeros([len(cell)+1,cell.shape[1]+1,*cell.shape[2:]])
    for (i,j) in [(0,0),(0,1),(1,0),(1,1)]:
        p=z[i:i+len(cell),j:j+cell.shape[1]]
        np.maximum(p,cell,out=p)
    return z


@lru_cache(10)
def side(band,small,rate):
    """Use -2 for a fixed zero variable and -1 for the single-variable grid."""
    if band==-2:
        _,scale,tail=grid(True)
        return (np.rint(scale)[None,:]+0j,np.ones_like(scale)[None,:],np.ceil(scale)[None,:],np.array([np.ceil(tail)]))
    one=band<0
    omega,scale,tail=grid(one)
    z=(1+rate)*.5+1j*(1-rate)*omega
    L,R=band_values[band:band+2] if not one else (0,1)
    R=R if small or one else 5.
    cmax=1 if not small else (.332,.530,.686,.755,.825,1.)[band]
    if one:
        scales=np.linspace(0,1,21)**2
        nn=54
    else:
        scales=np.linspace(0,cmax,37)
        nn=round(54*(np.sqrt(R)-np.sqrt(L))+6 if L else 86.4*np.sqrt(R))
    b=L+(R-L)*np.linspace(0,1,nn+1)**(1.6 if L else 3)
    v=[(b*0,b)]
    if L:
        s=L*np.linspace(0,1,27)**3
        v.append((s,L-s))
    low,high=scales[:-1,None],scales[1:,None]
    z0=z**2*.5
    w=cost(z,scales[:,None])
    z1=cost(z.real,high)-np.log1p((high*z.imag/(1-low*z.real))**2)/(2*high**2)
    delta=high-low
    mid=(high+low)/2
    D=1-high*z.real
    E=np.hypot(D,low*z.imag)
    # Derivatives evaluated by differentiating the quotient H(c,z) directly
    g=cost(z,mid)
    gg=z**2/(1-mid*z)
    derivatives=[g,(gg-2*g)/mid,(gg*z*mid/(1-mid*z)-3*gg+6*g)/mid**2]
    norms=[0]*4
    for j in range(3,-1,-1):
        norms[j]=math.factorial(j)*abs(z)**(j+2)/np.maximum((j+2)*D**(j+1),E**(j+1))
        if j<3:norms[j]=np.minimum(norms[j],np.abs(derivatives[j])+delta*.5*norms[j+1])
    parts=[]
    for typ,(u,t) in enumerate(v):
        u,t=u[:,None,None],t[:,None,None]
        l=u*z0.real+t*z1
        bound=np.exp(np.maximum(l[1:],l[:-1]))
        nb=np.maximum(t[1:],t[:-1])
        slope=norms[0] if typ==0 else np.minimum(norms[0]+abs(z0),abs(g-z0)+delta*.5*norms[1])
        err=(slope*np.diff(t,axis=0))**2+delta**2*nb*(norms[2]+nb*norms[1]**2)
        s=(scale*np.exp(u*z0+t*w))
        phi=np.rint(s.real)+1j*np.rint(s.imag)
        eps=4+spread(np.ceil(bound*scale*np.minimum(2.,err/8)))
        ceiling=4+spread(np.ceil(bound*scale))
        last=spread(np.ceil(tail*bound[:,:,-1]))
        parts.append((phi,eps,ceiling,last))
    return tuple(np.concatenate(y).reshape(-1,len(scale)) if j!=3 else np.concatenate(y).ravel() for j,y in enumerate(zip(*parts)))


band_values=[0,.055,.14,.235,.285,.34,5]


def pair(l,s,t,shift,supplied,M):
    """Recover the integer minimum and compare the lower bound after periodization."""
    single=l<0
    (u,e,f,p)=side(l,False,s)
    (v,h,k,q)=side(-2 if single else l,l<5,t)
    freq=grid(single)[0]
    rotation=A*np.exp(-1j*freq*shift)
    rounded=(np.rint(rotation.real)+1j*np.rint(rotation.imag))*u
    x=np.column_stack((np.floor(rounded.real/A+.5),np.floor(rounded.imag/A+.5),f,e,p))
    y=np.column_stack((v.real,v.imag,-h,-k,-q))
    bound=sum(int(i)*int(j) for i,j in zip(np.abs(x).max(0),np.abs(y).max(0)))
    assert bound<2**53,(l,s,t,bound)
    # Multiply the rounded tables together and recheck the minimizing pair with integers.
    prod=x@y.T
    i,j=np.unravel_index(np.argmin(prod),prod.shape)
    result=sum(int(u)*int(v) for u,v in zip(x[i],y[j]))
    assert result==prod[i,j]
    h,theta,W,U=(.145,.4,1,0) if single else (.092,.35,5,5)
    period=0
    for eps in [theta,-theta]:
        a=s+(.5+eps)*(1-s)
        b=t+(.5-eps)*(1-t)
        period+=np.exp(-W*a-U*b-shift*eps)/(1-a)**W/(1-b)**U
    floor=(result/(B*B)-period/np.expm1(2*np.pi*theta/h))*(np.exp(shift/2) if single else 1)
    return len(x)*len(y),result-M,floor-supplied*1.e-8,i,j,bound

def fourier():
    tests=[]
    for l,i,j,k,v,m in np.loadtxt(root/'minima.txt',dtype=int):
        tests.append((l,i/50,j/50,k/100,v,m))
    first=len(tests)
    for i,k,v,m in np.loadtxt(root/'single.txt',dtype=int):
        tests.append((-1,i/1000,0.,k/1000,v,m))
    assert first==62 and len(tests)-first==7
    out=[]
    for n,r in enumerate(tests):
        if n and tests[n-1][0]!=r[0]:
            side.cache_clear()
        size,error,margin,a,b,bound=pair(*r)
        assert error==0 and margin>0,(r,error,margin,a,b)
        out.append((size,margin,bound))
    m=sum(row[0] for row in out[:first])
    s=sum(row[0] for row in out[first:])
    assert m==515966517 and s==8085
    print('Fourier minima matched',first,'pair and',len(out)-first,'single')
    print('Vertex pairs',m,'single vertices',s)
    print('Smallest Fourier rounding margin %.8g'%min(row[1] for row in out))
    print('Largest absolute sum bound',max(row[2] for row in out))

if __name__=='__main__':
    entropy()
    fourier()
