"""Upper bounds for the regular entropy at all density nodes."""
from pathlib import Path
from flint import arb as R, ctx
root=Path(__file__).resolve().parent
steps=[12,18,22,25,27,29,31,33,34,35,36,37,38,39,40,42,44,46,48,50]

def need(test,*data):
    if not test:
        raise ArithmeticError(data)

def candidates(p):
    z=R(2).sqrt()*(2*p-1).erfinv()
    need(abs(z)<2)
    for m in range(1,128):
        nu=R(m)/2
        a=1/nu.sqrt()
        y=nu*(1-1/(9*nu)+z*a/3)**3
        scale=(nu+1).rgamma()
        def stats(y):
            need(y>0)
            return y.gamma_lower(nu,regularized=1),scale*y**nu*(-y).exp()
        # The bound is valid for any y>0. These steps just select a useful y.
        for _ in range(4):
            P,Q=stats(y)
            y=(y-(P-p)*y/(nu*Q)).mid()
        P,Q=stats(y)
        theta=(Q+(P-p)*(y/nu-1))/p
        yield a,theta
    c=(-z*z/2).exp()/((2*R.pi()).sqrt()*p)
    for j in range(128):
        u,v=R(j)/1024,R(j+1)/1024
        q=z*z/24-R(1)/9
        bound=c*(1+(u*z).max(v*z)/3+(u*u*q).max(v*v*q))
        yield v,v*bound

def check_scalar(p,s,K):
    # K bounds the full cost at s, without dividing by s squared.
    need(0<p<1 and 0<s<1 and K>0)
    for a,b in candidates(p):
        x=s*b
        need(a>0 and 0<x<1)
        need(-x-(1-x).log()<K*a*a,p,s,K,a,b)

def row(index):
    p=R(index)/1000
    best=[R(0)]*len(steps)
    for a,b in candidates(p):
        need(a>0 and b>0 and b<2,index,a,b)
        for i,k in enumerate(steps):
            s=R(k)/100
            x=s*b
            cost=(-x-(1-x).log())/(s*a)**2
            best[i]=best[i].max(cost)
    return [int((v*10**8).upper().ceil().unique_fmpz()) for v in best]

def table():
    with ctx.workprec(128):
        return [row(j) if 201<=j<=800 else [0]*len(steps) for j in range(1001)]

def verify():
    data=[list(map(int,s.split())) for s in (root/'normal.txt').read_text().splitlines()]
    need(data==table())
    print('Normal cost table matched',len(data),len(steps),flush=True)
if __name__=='__main__':
    verify()

