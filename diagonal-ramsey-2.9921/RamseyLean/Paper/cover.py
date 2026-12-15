"""Check the interpolation parameters and the entire Ramsey descent.
Run gamma.py, normal.py separately to verify the input tables.
"""
from pathlib import Path
from fractions import Fraction as Q
from bisect import bisect_left
from functools import lru_cache
from flint import arb as R,ctx
from normal import steps,check_scalar
ctx.prec=144
root=Path(__file__).resolve().parent
def need(test,*msg):
    if not test:
        raise ArithmeticError(msg)
def rb(v):
    return R(v.numerator)/v.denominator
def J(d,t):
    if t==0:return R(0)
    w=d+(1-d)*t
    return w*(w/d).log()+(1-w)*(1-t).log()
def f(x):
    return x.exp()-1-x
def int1(x):
    need(x.denominator==1,x)
    return int(x)
@lru_cache(None)
def rates():
    data=[[int(x) for x in s.split()] for s in (root/'normal.txt').read_text().splitlines()]
    need(len(data)==1001 and all(len(v)==len(steps) for v in data))
    return data
def K(d,r):
    need(201<=d<=800 and 0<=r<=50)
    return R(rates()[d][bisect_left(steps,r)])/10**8
def gamma():
    rows=[]
    for line in (root/'minima.txt').read_text().splitlines():
        l,i,j,z,v,m=map(int,line.split())
        need(0<=l<=5 and 0<=i<50 and 0<=j<50 and v>0)
        rows.append((l,i,j,R(z)/100,R(v)/10**8))
    return rows
def branch(t,d,mu,D,h,k,density):
    need(0<h<100 and 2*t<=k<=50,t,h,k)
    a,b,r,x=Q(h,100),Q(100-h,100),Q(k,100),Q(t,50)
    v=(x-a*r)/b
    need(0<=v<=x<1)
    u=Q(0)
    q=b*v+a*u
    need(u<=x and 0<=q<=x)
    t,a,b,r,v,u,q,e=map(rb,(x,a,b,r,v,u,q,x-q))
    y=rb(density)
    price=mu*(b*J(y,v)+a*r*r*K(d,k))
    difference=mu*J(y,t)-price
    need(difference>0 if k else difference==0,difference)
    return (D*price.exp(),t,a,b,v,u,q,e,difference)
def control(x,y,A,m,H):
    P,t,a,b,v,u,q,e,L=x
    s=y[1]
    rho=A/f(A)
    C=(L+e*m*rho).exp()-1
    p=(C*(1+(1-q)*rho)).max(b*(f((1-a*u)*H/b)-f(v*H))/f(H)-1)
    lhs=(a*(1-u*s)+b*(1-v*s)*v)/(1+p)
    rhs=(a*(t-u)+b*(t-v))*(((1+a*(t-u)/b)*H).exp()-1)/((1+p)*H)
    return p,lhs,rhs
stats={}
def margin(label,x,lim='0'):
    need(x>R(lim),label,x)
    z=x.lower()
    if label not in stats or z<stats[label]:
        stats[label]=z
def interpolate(row,band,r1,r2,table):
    idx,h,k,g,w,A,m=row
    need(0<=idx<len(table))
    ell,i,j,z,W=table[int1(idx)]
    need(ell==band and A>0 and m>0)
    A,m=map(rb,(A,m))
    x=branch(j,r2[0],r2[1],r1[2]*(-z/2).exp(),h,int1(k),r2[3])
    y=branch(i,r1[0],r1[1],r2[2]*(z/2).exp(),g,int1(w),r1[3])
    P,Q=x[0],y[0]
    S=P+Q
    margin('Fourier comparison',W-S,'0.000001')
    H=A/(1-x[7].max(y[7]))
    px,ax,bx=control(x,y,A,m,H)
    py,ay,by=control(y,x,A,m,H)
    margin('slope',ax-by)
    margin('slope',ay-bx)
    margin('small jump',S-P*(px*m).exp()-Q*(-m).exp())
    margin('small jump',S-Q*(py*m).exp()-P*(-m).exp())
    margin('large mass',S-P*(x[-1]-m).exp()-Q*y[-1].exp())
    margin('large mass',S-P*x[-1].exp()-Q*(y[-1]-m).exp())
    return P,Q,W
def verify():
    data=iter(enumerate((root/'cover.txt').read_text().splitlines(),1))
    line_no=0
    def read():
        nonlocal line_no
        line_no,record=next(data)
        return [Q(x) for x in record.split()]
    def scalar():
        x,=read()
        return rb(x)
    ga=gamma()
    singles=[]
    for record in (root/'single.txt').read_text().splitlines():
        i,z,v,m=map(int,record.split())
        need(0<=i<1000 and v>0)
        singles.append((R(i)/1000,R(z)/1000,R(v)/10**8))
    n=400
    F={}
    F[0]=F[n]=scalar()
    for i in range(4,201):
        x,=read()
        if i==200:need(x==Q("0.547979446"))
        F[i]=F[n-i]=rb(x)
    eta=R(1)/10**8
    need(all(x>eta for x in F.values()))
    z=R(4)/n
    need(F[0]-eta>-(1-z).log() and F[4]-eta>-z*z.log()-(1-z)*(1-z).log())
    base=(2*F[200]).exp()
    need(R('2.99205036143')<base<R('2.99205036144')<R('2.9921'))
    knots=[(i,n*v) for i,v in F.items() if i<n]
    def support(x,m):
        need(x>m*F[n],x,m)
        return max(((m*v-i*x)/(n-i)).upper() for i,v in knots)
    def test(i,m,r,s):
        for j in [i-1,i]:
            margin('descent at endpoints',F[j]-((n-j)*r+j*s)/(n*m),'0.000001')
    def single(i,params,rev):
        cost=R(int1(params[-1]))/10**10
        params=params[:-1]
        if len(params)==4:
            p,r,w=map(rb,params[:3])
            k=int1(params[3])
            need(0<=k<len(singles) and 0<p<1 and 0<r<1 and w>0)
            need(1-p<=p*w)
            s,z,V=singles[k]
            xi=r
            x=-p.log()-w*((1-r)*V).log()
            c=J(p,s)+w*z-w*(r*V).log()
        else:
            p,r,h=map(rb,params)
            need(0<p<1 and 0<r<1 and h>1)
            g=p*(h-1)
            s=g/(1+g)
            xi=r*(1+g)/(g+r)
            z=(1-p)*h.log()
            w=z*g/(1-r)
            x=-p.log()-w*(1-r).log()+z*r/(1-r)
            c=-w*r.log()-(1+g).log()+p*h.log()
        check_scalar(p,s,cost)
        need(0<xi<1 and w>0)
        a=R(26)/100
        alpha=R(85)/100*(1-xi)
        beta=1-alpha
        Delta=alpha*(J(p,s)-cost)/w
        need(Delta>0)
        u=R(51)/50*xi/(1-xi)*(Delta.exp()-1)
        need(0<u<1)
        m=-(1-u).log()
        t=a/f(a)
        lim=((Delta+t*alpha*s*m).exp()-1)*(1+t*(1-beta*s))
        lim=lim.max(beta*(f(a/beta)-f(s*a))/f(a)-1)
        red=(1-xi)*(-m).exp()
        margin('scalar large mass',1-red-xi*Delta.exp())
        margin('scalar small mass',1-red-xi*(lim*m).exp())
        c-=w*Delta
        need(c>0)
        y=support(x,R(1))+c
        test(i,1+w,*((y,x) if rev else (x,y)))
    for i in range(5,73):
        vec=read()
        single(i,vec,False)
        margin('degree from slope',F[i-1]+(n-i+1)*(F[i]-F[i-1])+(1-rb(vec[0])).log())
    example=False
    endpoints=0
    gamma_moment=R(5)**(R(3)/2)*R('-1.2').exp()
    need(gamma_moment>R('3.367'))
    boxes=0
    for i in range(73,201):
        vec=read()
        need(len(vec)==9 and vec[6]>=0)
        single(i,vec[:3]+[vec[7]],False)
        single(i,vec[3:6]+[vec[8]],True)
        left=1-vec[3]
        for k in range(int1(vec[6])):
            right,a,b,d,e=read()
            need(0<left<right<1,i,k,left,right)
            a,b,d,e=map(rb,(a,b,d,e))
            need(min(a,b,d,e)>0)
            p,q=(int(-((-v*1000)//1))-1 for v in (left,1-right))
            low1=left-Q(1,10**9)
            low2=1-right-Q(1,10**9)
            for g,v,w in [(p,low1,a),(q,low2,b)]:
                need(201<=g<=800 and g<=1000*v,g,v)
                margin('variance',5-2*w*K(g,0))
            if i in (152,153) and left<Q('.5862')<right:
                need(line_no=={152:6301,153:6393}[i])
                c=d*(1/rb(low2))**b
                upper=c+e
                need(upper<R('2.832' if i==152 else '2.774'))
                wider=c+2*e*(a*J(rb(low1),R(1)/2)-R(1)/2).exp()
                need(wider<R('2.993' if i==152 else '2.938'))
                endpoints+=1
            x=(p,a,d,low1)
            y=(q,b,e,low2)
            for band in range(6):
                interpolate(read(),band,x,y,ga)
                rev=read()
                P,Q2,W=interpolate(rev,band,y,x,ga)
                if i==153 and left<Q('.5862')<right and band==0:
                    need(rev[0]==12 and W-P-Q2>R('0.002889') and P+Q2<R('0.888797'))
                    need(line_no==6395 and ga[12][1:3]==(16,8))
                    need(abs(ga[12][3]+R('.09'))<R('1e-30'))
                    need(abs(W-R('.89168623'))<R('1e-30'))
                    def cdf(t):
                        return t.sqrt().erf()-2*(t/R.pi()).sqrt()*(-t).exp()
                    u=R(363)/272
                    power=-R(3)/2
                    direct=(R('-1.155').exp()*R('.2')**power*cdf(u*R('.2'))+
                            R('-.429').exp()*R('.744')**power*(1-cdf(u*R('.744'))))
                    need(R('.89588806')<direct<R('.89588807'))
                    print('Rank-three expectation',direct)
                    print('Rank-three comparison, row',rev[0],'gap',W-P-Q2)
                    example=True
            for z in map(rb,(left,right)):
                u=-a*z.log()-d.log()
                v=-b*(1-z).log()-e.log()
                test(i,1+a+b,u+support(v,b),v+support(u,a))
            left=right
            boxes+=1
        need(left>=vec[0],i)
    need(example and endpoints==2 and next(data,None) is None)
    lower={'descent at endpoints':'1.19e-6','degree from slope':'1.19e-5',
           'scalar large mass':'1.69e-6','scalar small mass':'1.31e-5',
           'variance':'4.09e-2','Fourier comparison':'1.41e-6','slope':'.03339',
           'small jump':'1.37e-8','large mass':'1.77e-7'}
    for key,bound in lower.items():
        need(stats[key]>R(bound),key,stats[key])
    print('Knots',len(F),'one-column choices',68+2*128)
    print('Degree intervals',boxes,'tilt tests',12*boxes,'descent endpoint checks',2*(68+2*128)+4*boxes)
    for label,s in stats.items():
        print('minimum',label,s)
    print('profile base',base)
if __name__=='__main__':
    verify()
