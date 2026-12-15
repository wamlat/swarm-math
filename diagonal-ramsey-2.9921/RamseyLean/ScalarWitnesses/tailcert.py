"""Generate candidates for the large rank tests."""
from numeric import *
from scipy.special import ndtri
from math import isqrt
def raiseHi(x):return x**32//E**31+1
def expHi(x):
    u=x//256+1
    return raiseHi(raiseHi(E*(poly(u)*(169*D)+14*u**13)//(den*169*D)+1))
def bracket(p):
    n=abs(2*p.numerator-p.denominator)
    d=p.denominator
    l=max(0,int(abs(ndtri(float(p)))*A))
    u=l+1
    def lo(l):
        if not l: return True
        x=l*l
        return x*(sweep(x,1,36,True)*d*E)**2 <= E*expLo(x)*factor(1)*(E*n)**2
    def hi(u):
        x=u*u
        return E*expHi(x)*1570796326794896619235000*(E*n)**2<= x*(sweep(x,1,36,False)*d*E)**2
    while not lo(l):l-=1
    while not hi(u):u+=1
    assert u-l<=4
    y=isqrt(E**4//(4*expLo(l*l)*factor(1)))+1
    assert y<10**25
    return l,u,y
def run(index):
    row=groups[index]
    p=row[0][0]
    l,u,y=bracket(p)
    assert l<=u and u<10**13
    M=1024
    h=72*M*M*E
    bad=[]
    for i in range(128):
        a=i if 3*u*u<=8*E else i+1
        s=h+24*M*A*((i+1)*u if p>=Q(1,2) else -i*l)+a*a*(3*u*u-8*E)
        assert s>0
        b=(i+1)*s*y*p.denominator//(M*h*p.numerator)+1
        if not check(row,b,(i+1)**2,M*M):bad.append(i)
    return l+10**13*(u+10**13*y),bad
if __name__=='__main__':
    import time
    start=time.monotonic()
    Path('tdata').mkdir(exist_ok=True)
    bad=[]
    for i in sorted(groups):
        w,z=run(i)
        if z:bad.append((i,z[:8]))
        Path('tdata',str(i)).write_text(str(w))
    print('bad',len(bad),bad[:9])
    print(len(groups),round(time.monotonic()-start,1))
