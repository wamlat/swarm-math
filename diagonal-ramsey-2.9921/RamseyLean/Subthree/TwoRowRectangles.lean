import Subthree.TwoRowTest

/-! Expand a weighted selection as a sum over the candidates and both finite alphabets, using empty rectangles for rejected code pairs. -/
noncomputable section
namespace Subthree.Frob
open Overlaps Real Filter Finset Ultra Cells
open scoped Topology Classical
variable {W I A : Type} [Fintype I] [Fintype A]

variable [Fintype W]

def TwoRow.left (D : TwoRow W I A) (c : I × A × A) :=
  univ.filter fun v => D.tag true c.1 v = c.2.1 ∧ D.accept c.1 c.2.1 c.2.2

def TwoRow.right (D : TwoRow W I A) (c : I × A × A) :=
  univ.filter fun v => D.tag false c.1 v = c.2.2

omit [Fintype I] in
lemma TwoRow.one (D : TwoRow W I A) (w : W × W) (u : I) (x : ℝ) :
    (∑ a : A × A, if w.1 ∈ D.left (u,a) ∧ w.2 ∈ D.right (u,a) then x else 0) =
      if D.passes w u then x else 0 := by
  rw [sum_eq_single (D.tag true u w.1,D.tag false u w.2)]
  · simp [left,right,passes]
    rfl
  · intro a _ ha
    apply ite_eq_right
    intro h
    exact ha (Prod.ext (mem_filter.mp h.1).2.1.symm (mem_filter.mp h.2).2.symm)
  simp

lemma TwoRow.expand (D : TwoRow W I A) (w : W × W) (X : I → ℝ) :
    (∑ c : I × A × A, if w.1 ∈ D.left c ∧ w.2 ∈ D.right c then X c.1 else 0) =
    ∑ u ∈ D.picks w, X u := by
  rw [Fintype.sum_prod_type,picks,sum_filter]
  exact sum_congr rfl fun u _ => D.one w u (X u)

end Subthree.Frob
