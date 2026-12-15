import Subthree.MaskedOverlap
import Subthree.Pivot

/-! The overlap of any kept set of columns agrees exactly with the score after numbering the graph. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology
open Overlaps.Cert (Arm)
variable {s : Setting} {P : Plan s}

namespace State
variable (x : State P)

def keptIndex (j : Bool) (T : Finset x.V) : Finset (Fin (x.col j).m) := by
  cases j <;> exact T.image (Fintype.equivFin x.V)

lemma mask_sum {V : Type} [Fintype V] {p r : ℝ} (A : Arm V p r)
    {m n : ℕ} (f : Fin m → V) (hn : 0 < n) (T : Finset V) (i v : Fin m) :
    (Matrix.column A n f hn).overlap (T.image (Fintype.equivFin V)) i v =
    Weighted.masked A.ν (fun w y => Matrix.L A n (f w) y) (Matrix.scale A n) T i v := by
  simp only [Ramsey.Column.overlap,Matrix.column,Weighted.masked]
  erw [sum_image (Fintype.equivFin V).injective.injOn]
  simp only [Equiv.symm_apply_apply]

theorem masked_transfer (j : Bool) (T : Finset x.V) (i v : Fin x.count) :
    (x.col j).overlap (x.keptIndex j T) i v =
      Weighted.masked (x.columnLaw j) (x.entries j) (x.factor j) T (x.rows i) (x.rows v) := by
  cases j
  · exact mask_sum x.blue x.label (Nat.zero_lt_of_lt x.K.hn) T i v
  exact mask_sum x.red x.label (Nat.zero_lt_of_lt x.K.hn) T i v


end State

end Subthree
