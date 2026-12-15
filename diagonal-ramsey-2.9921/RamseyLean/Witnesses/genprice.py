from witness import *
from collections import defaultdict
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
def tree(lo,hi):
    if lo==hi:
        return str(sum(c*T**j for j,c in book.get(lo,{}).items()))
    m=(lo+hi)//2
    return '(if i ≤ '+str(m)+' then\n'+tree(lo,m)+' else\n'+tree(m+1,hi)+')'
target=SRC/'RateData.lean'
target.write_text('''import Subthree.ChargesDue

/-! Integer rates needed by the two-column records, grouped by density.
An empty slot has value zero. Matching a request to an empty slot fails. -/
namespace Subthree.Regular
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

def rates (i : ℕ) : ℕ :=
  if i < '''+str(min(book))+''' then 0 else if '''+str(max(book))+''' < i then 0 else
  '''+tree(min(book),max(book))+'''

end Subthree.Regular
''')
print('Used',len(book),'rows with',sum(map(len,book.values())),'entries')

