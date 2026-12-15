from pathlib import Path
import sys
sys.set_int_max_str_digits(0)
mode=sys.argv[1] if len(sys.argv)>1 else 'small'
assert mode in ('small','tail')
prefix=mode.title()
src=Path('project/Subthree')/prefix
src.mkdir(exist_ok=True)
def theorem(a,b):return f'{mode}_{a:04d}_{b:04d}'
def combine(names):
    if len(names)==1:return names[0]
    i=len(names)//2
    return '(Complete.join '+combine(names[:i])+' '+combine(names[i:])+')'
def read(i):
    p=Path('wdata' if mode=='small' else 'tdata')/str(i)
    if not p.is_file():return '0'
    return p.read_text().strip()
name='PriceRows' if mode=='small' else 'PriceTail'
up='namespace Subthree.Regular.Enclose'
end='end Subthree.Regular.Enclose'
defs='set_option maxRecDepth 60000\nset_option maxHeartbeats 4000000000'
blocks=[]
imports=[]
files=[]
indices=[0]+list(range(235,775,30))+[775]+list(range(1000,1324,36))+[1324]
for i,j in zip(indices,indices[1:]):
    lines=['import Subthree.'+name,'',f'/-! Certified {mode} tests on the half-open index interval [{i},{j}). -/',up,defs,'']
    sub=[]
    for k in range(i,j):
        w=read(k)
        if w=='0' and (len(sub)>0 and read(k-1)=='0') and sub[-1][1]-sub[-1][0]<45:
            sub[-1][1]+=1
        else:
            sub.append([k,k+1])
    names=[]
    for k,l in sub:
        data=',\n    '.join(read(a) for a in range(k,l))
        n=theorem(k,l)
        names.append(n)
        lines+=[f'theorem {n} : Complete {mode} {k} {l} :=',f'  of_batch [{data}] (by decide +kernel)','']
    n=theorem(i,j)
    if len(sub)>1:
        lines+=[f'theorem {n} : Complete {mode} {i} {j} :=','  '+combine(names),'']
    blocks.append(n)
    lines+=[end]
    file=f'Rows{i:04d}'
    files.append(prefix+'/'+file)
    imports.append(f'import Subthree.{prefix}.{file}')
    (src/(file+'.lean')).write_text('\n'.join(lines)+'\n')
lines=imports+['',up,'',f'theorem {mode}_all : Complete {mode} 0 1324 :=','  '+combine(blocks),'',end]
(src.parent/(prefix+'Table.lean')).write_text('\n'.join(lines)+'\n')
files.append(prefix+'Table')
Path(mode+'.list').write_text('\n'.join(files)+'\n')
print(mode,len(files),len(blocks),indices)
