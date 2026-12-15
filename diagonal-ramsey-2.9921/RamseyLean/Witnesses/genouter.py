from genjoint import *

def line(v):
    return f'(scaled {v.numerator} {v.denominator})'

def outer(w,row):
    _,W,u,P,_,a,_,c,_=w
    assert u==0
    p=units(P)
    mu=Q(S,W)
    off=row[1]/(row[0]*(row[2]-1)) if len(row)==4 else Q(0)
    R=units(20)+coarse(exp(float(off-(units(a)-coarse(-log(p)))*mu)))
    B=units(100)+coarse(exp(-float(units(c)*mu)))
    rd=limit(R,p,p)
    bd=limit(B,1,1)
    assert units(W)*(coarse(-log(R))+off)+coarse(-log(p))<=units(a)
    assert units(W)*coarse(-log(B))<=units(c)
    r=row[1]
    K=row[-1]/10**10
    if len(row)==4:
        g=row[0]*(row[2]-1)
        t=g/(1+g)
        contact=r/g
        method=f'.line {line(t)} {line(contact)}'
        weight=hi(t*contact)/lo(1-t)/t
        V=1+contact
        xi=r*(1+g)/(g+r)
    else:
        i=int(row[3])
        t=Q(solo[i][0],1000)
        weight=shift(Q(solo[i][1],1000))
        V=Q(solo[i][2],10**8)
        method=f'.sharp {i}'
        xi=r
        assert 2*mu*K<=t*t
    A=Q(26,100)
    rho=up(A/flo(A))
    beta=up(1-Q(85,100)*(1-xi))
    b=branch(t,t,beta,B*weight,p,mu,K)
    Z,bfull=b[5:7]
    assert R+Z<V, float(V-R-Z)
    gap=coarse(log(bfull/Z))
    assert Z*lo(gap)>=bfull
    m=coarse(-log(1-1.02*float(Z/R)*(exp(gap)-1)))
    raw,q=control(b,m,A,rho,False)
    assert R/lo(m)+Z*max(hi(gap),hi(q*m))<=R+Z
    return f'⟨{method},{rd},{bd},{pack(A,A,rho,m,gap)},{raw}⟩'

def generate_outer():
    folder=SRC/'Joint'
    lines=[]
    imports=[]
    modules=[]
    for i,o,b in readrows():
        group=(i-4)//20*20+4
        if i==group:
            lines=['import Subthree.OuterData',f'import Subthree.Table.Rows{group:03d}','','/-! One-column test data for the outer plans. -/','namespace Subthree.Numeric.Data','open Grid.Table','set_option maxRecDepth 30000','set_option maxHeartbeats 100000000','']
        r=outer(*o[0])
        lines.extend([f'def front{i} : OuterData := {r}',f'theorem frontOk{i} : front{i}.ok block{i}.red = true := by decide +kernel'])
        if len(o)==2:
            z=outer(*o[1])
            lines.append(f'def rear{i} : OuterData := {z}')
            lines.append(f'theorem rearOk{i} : (match block{i}.lane with | .high a _ => rear{i}.ok a | _ => false) = true := by decide +kernel')
        lines.append('')
        if i==group+19 or i==199:
            name=f'Outer{group:03d}'
            (folder/(name+'.lean')).write_text('\n'.join(lines+['end Subthree.Numeric.Data','']))
            modules.append('Joint/'+name)
            imports.append('import Subthree.Joint.'+name)
    (ROOT/'outer.order').write_text(' '.join(modules))
    (ROOT/'outer.imports').write_text('\n'.join(imports)+'\n')

if __name__=='__main__':generate_outer()
