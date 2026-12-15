"""Write the rounded rational descent table. Lean checks the output independently.
Run in Paper/ with the numerical inputs present.  No external libraries required.
"""
from decimal import Decimal as D, getcontext, ROUND_CEILING
from pathlib import Path
getcontext().prec=65
root=Path(__file__).resolve().parent
out=root.parent/'Subthree'
S=10**12
def ceil(x): return int(x.to_integral_value(rounding=ROUND_CEILING))
def need(x):
    if not x: raise ArithmeticError()
def rnd(x): return ceil(x*S)
def fill(*args):return '⟨'+', '.join(map(str,args))+'⟩'
def lis(xs):return '['+', '.join(map(str,xs))+']'
data=iter((root/'cover.txt').read_text().splitlines())
def read():return list(map(D,next(data).split()))
F={}
for j in [0,*range(4,201)]:
    v,=read()
    need(v*S==int(v*S))
    F[j]=F[400-j]=int(v*S)
single_data=[]
for line in (root/'single.txt').read_text().splitlines():
    i,j,v,_=map(D,line.split())
    single_data.append((i/1000,j/1000,v/10**8))
def sup(a,u):
    return max((400*u*F[j]-S*j*a + (400-j)*S-1)//((400-j)*S) for j in F if j<400)
def row(i,d,p,q,w,u,a,c):
    b,e=sup(a,S),sup(c,u)
    need(0<p<d<S and 0<q and q+d<S and w>0 and u>=0 and min(a,b,c,e)>=0)
    need(400*F[400]<=400*a and u*F[400]<=S*c)
    for j in [i,i+1]:
        need(S*((400-j)*(a+e)+j*(b+c))<400*(S+w+u)*F[j])
    return fill(p,q,fill(a,b,c,e))
def outer(i,line):
    p,r,*args,m=line
    k=m/10**10
    if len(args)==2:
        w,idx=args
        s,z,V=single_data[int(idx)]
        xi=r
        x=-p.ln()-w*((1-r)*V).ln()
        c=(p+(1-p)*s)*((p+(1-p)*s)/p).ln()+(1-p)*(1-s)*(1-s).ln()+w*z-w*(r*V).ln()
    else:
        h,=args
        g=p*(h-1)
        s=g/(1+g)
        xi=r*(1+g)/(g+r)
        z=(1-p)*h.ln()
        w=z*g/(1-r)
        x=-p.ln()-w*(1-r).ln()+z*r/(1-r)
        c=-w*r.ln()-(1+g).ln()+p*h.ln()
    J=(p+(1-p)*s)*((p+(1-p)*s)/p).ln()+(1-p)*(1-s)*(1-s).ln()
    c-=D('.85')*(1-xi)*(J-k)
    d=rnd(p)
    W=rnd(w)
    z=row(i,d,d-2,1,W,0,rnd(x)+20000,rnd(c)+20000)
    return d,fill(d,fill(W,0),z)
def block(i):
    if i<72:
        d,o=outer(i,read())
        cap=rnd(-(1-D(d)/S).ln())+1000
        need(cap+(400-i)*F[i]<F[i]+(400-i)*F[i+1])
        return fill(i,o,'.low '+str(cap))
    h=read()
    d,o=outer(i,h[:3]+[h[-2]])
    db,ob=outer(399-i,h[3:6]+[h[-1]])
    first=S-db
    spans=[]
    for _ in range(int(h[6])):
        right,a,b,d1,d2=read()
        last=rnd(right)
        w=ceil(S/a)
        u=int(w*b)
        def endpoint(j):
            p=j-100
            q=S-j-100
            r=ceil(-S*(D(p)/S).ln()-w*d1.ln())+20000
            c=ceil(-u*(D(q)/S).ln()-w*d2.ln())+20000
            return row(i,j,p,q,w,u,r,c)
        spans.append(fill(last,fill(w,u),endpoint(first),endpoint(last)))
        first=last
        for _ in range(12): read()
    need(first>=d)
    return fill(i,o,'.high '+ob+' '+lis(spans))
def main():
    rows={}
    (out/'Table').mkdir(exist_ok=True)
    for i in range(4,200):
        rows[i]=block(i)
    need(next(data,None) is None)
    heads=[]
    for j in range(4,200,20):
        name='Rows'+str(j).zfill(3)
        heads.append('import Subthree.Table.'+name+'\n')
        src='''import Subthree.Checks

/-! Rational witnesses for the degree partition. -/
namespace Subthree.Grid.Table
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

'''
        for i in range(j,min(j+20,200)):
            src+=f'def block{i} : Block := {rows[i]}\ntheorem ok{i} : block{i}.ok = true := by decide +kernel\n\n'
        (out/'Table'/(name+'.lean')).write_text(src+'end Subthree.Grid.Table\n')
    template=''.join(heads)+'''
namespace Subthree.Grid.Table
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
def rows : List Block := '''+lis(['block'+str(i) for i in rows])+'''

theorem ordered : rows.map Block.i = List.range' 4 196 := by decide +kernel
theorem certified : rows.all Block.ok = true := by
  simp only [rows, List.all_cons, List.all_nil, Bool.and_true, '''+', '.join('ok'+str(i) for i in rows)+''']

theorem lookup {i : ℕ} (h : 4 ≤ i) (h' : i < 200) :
    ∃ b ∈ rows, b.i = i ∧ b.ok = true := by
  have hmem : i ∈ rows.map Block.i := by
    rw [ordered]
    exact List.mem_range'.mpr ⟨i-4, by omega, by omega⟩
  obtain ⟨b,hb,e⟩ := List.mem_map.mp hmem
  exact ⟨b,hb,e,List.all_eq_true.mp certified b hb⟩

end Subthree.Grid.Table
'''
    (out/'Table.lean').write_text(template)
if __name__=='__main__': main()

