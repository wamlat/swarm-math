import Subthree.SlotNuclear

/-! Recover concrete operator and degree bounds from the uniform
truncation estimate. They are unchanged under padding. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded


variable {δ H C : ℝ} {R : I → I → ℝ} {d : ℕ}

omit [Fintype I] in
lemma degree_card {a : ℕ} (hd : 0 < δ) (he : H/δ ≤ d)
    (ha : (a:ℝ)*δ ≤ H) : a ≤ d :=
  by exact_mod_cast ((le_div_iff₀ hd).mpr ha).trans he

lemma thin_matrix (hs : Mixed.Sparse R δ H C) (hd : 0 < δ) (he : H/δ ≤ d) :
    Thin (Matrix.of R) d ∧ Thin (Matrix.of R)ᵀ d := by
  classical
  constructor
  · intro i
    refine ⟨univ.filter fun j => R i j ≠ 0,degree_card hd he (hs.out i),?_⟩
    intro j hj
    exact by_contra fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
  intro i
  refine ⟨univ.filter fun j => R j i ≠ 0,degree_card hd he (hs.incoming i),?_⟩
  intro j hj
  exact by_contra fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)

variable [DecidableEq J]

def Ticket (X : Matrix J J ℝ) (d : ℕ) (H : ℝ) :=
  Thin X d ∧ Thin Xᵀ d ∧ Op X H

lemma ticket (u : I ↪ J) (hs : Mixed.Sparse R δ H C) (hd : 0 < δ) (hh : 0 ≤ H)
    (he : H/δ ≤ d) : Ticket (extend u (Matrix.of R)) d H := by
  obtain ⟨hr,hc⟩ := thin_matrix hs hd he
  refine ⟨thin_extend u hr,?_,extend_op u hh (Op.of_mixed hh (hs.schur hh))⟩
  rw [extend_transpose]
  exact thin_extend u hc

end Padded
end Subthree.Frob
