from witness import ROOT,SRC
head=(ROOT/'outer.imports').read_text()+(ROOT/'joint.imports').read_text()+'''import Subthree.Exhibit

/-! Each entry carries its own kernel proof. Projection onto the
underlying plans recovers the previously checked list definitionally. -/
namespace Subthree.Numeric
open Grid Grid.Table Data
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000

def record (b : Grid.Block) (w : OuterData) (u : Option OuterData) (xs : List Joint)
    (h : w.ok b.red = true) (hj : checkJoints (spans b) xs = true)
    (he : (match b.lane,u with
      | .low _,none => true
      | .high a _,some t => t.ok a
      | _,_ => false) = true) : Entry :=
  ⟨b,⟨w,u,xs⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h,hj⟩,he⟩⟩

'''
rows=[]
for n in range(4,200):
    if n<72:args=f'none [] frontOk{n} rfl rfl'
    else:args=f'(some rear{n}) joints{n} frontOk{n} price{n} rearOk{n}'
    rows.append(f'record block{n} front{n} '+args)

result=head+'def entries : List Entry :=\n  ['+',\n   '.join(rows)+''']

theorem same : entries.map Entry.block = Grid.Table.rows := by rfl

theorem located {b : Grid.Block} (h : b ∈ Grid.Table.rows) :
    ∃ e : Entry, e ∈ entries ∧ e.block = b := by
  rw [← same] at h
  exact List.mem_map.mp h

/-- Only the regular fees remain on the arithmetic side. Each
entry already has a proof of all the other scalar tests. -/
def Fees (F : Cost) : Prop := ∀ e ∈ entries, e.needs F

end Subthree.Numeric
'''
(SRC/'Catalogue.lean').write_text(result)
