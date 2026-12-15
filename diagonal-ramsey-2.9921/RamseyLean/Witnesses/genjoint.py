from witness import *
def limit(bid,p,q,fee=Q(0)):
    y=coarse(-log(bid))
    x=coarse(-log(p))
    z=coarse(-log(q))
    assert bid*lo(y)>=1 and p*lo(x)>=1 and q*lo(z)>=1
    return pack(bid,y,x,z,fee)
def data(w,x,y,rr):
    red=limit(x[2],units(w[3]),units(w[9]),Q(norm[x[3]][0],10**8))
    blue=limit(y[2],units(w[4]),units(w[10]),Q(norm[y[3]][0],10**8))
    pairs=['    ⟨'+multi(rr[k],1,x,y)+',\n     '+multi(rr[k+1],0,x,y)+'⟩' for k in range(0,12,2)]
    return f'⟨{red}, {blue},\n   ⟨'+',\n'.join(pairs)+'⟩⟩'
def generate():
    folder=SRC/'Joint'
    folder.mkdir(exist_ok=True)
    base=None
    paths=[]
    modules=[]
    head='''import Subthree.JointData
import Subthree.Table.Rows%03d

/-! Checked two-column witnesses for the degree spans. -/
namespace Subthree.Numeric.Data
open Grid.Table
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000000
'''
    for i,outer,joint in readrows():
        if i<72:continue
        if base==None:
            base=(i-4)//20*20+4
            lines=[head%base]
            path=folder/('Cases%03d.lean'%i)
            paths.append('Joint/'+path.stem)
            modules.append('import Subthree.Joint.'+path.stem)
            count=0
        assert base==(i-4)//20*20+4
        blob=',\n  '.join(data(*j) for j in joint)
        lines+=[f'def joints{i} : List Joint :=\n  [{blob}]',f'theorem price{i} : checkJoints (spans block{i}) joints{i} = true := by decide +kernel','']
        count+=len(joint)
        if count>=46 or i==199 or i==base+19:
            path.write_text('\n'.join(lines+['end Subthree.Numeric.Data','']))
            print(path.name, count,flush=True)
            base=None
    (ROOT/'joint.order').write_text(' '.join(paths))
    (ROOT/'joint.imports').write_text('\n'.join(modules)+'\n')
if __name__=='__main__':generate()
