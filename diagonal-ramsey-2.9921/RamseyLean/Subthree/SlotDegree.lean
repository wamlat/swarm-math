import Subthree.ListAlgebra

/-! Embedding a smaller matrix in the ambient coefficient space
preserves the row and column degree bounds. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable {A B : Matrix I J ℝ} {D : Matrix J K ℝ} {d e : ℕ}

variable [DecidableEq J] (u : I ↪ J)

omit [Fintype I] [Fintype J] in
lemma thin_slot : Thin (slot u) 1 := by
  intro i
  refine ⟨{u i},by simp,fun j hj => ?_⟩
  simp [slot,Ne.symm (notMem_singleton.mp hj)]

omit [Fintype I] [Fintype J] in
lemma thin_back : Thin (slot u)ᵀ 1 := by
  intro j
  by_cases h : ∃ i, u i = j
  · obtain ⟨i,rfl⟩ := h
    refine ⟨{i},by simp,fun l hl => ?_⟩
    simp [slot,u.injective.eq_iff,notMem_singleton.mp hl]
  refine ⟨∅,by simp,fun i _ => ?_⟩
  simp [slot,not_exists.mp h i]

omit [Fintype I] [Fintype K] in
lemma thin_sample {R : Matrix J K ℝ} (h : Thin R d) : Thin (slot u * R) d :=
  by simpa only [one_mul] using (thin_slot u).times h

omit [Fintype I] [Fintype K] in
lemma thin_sample_back {R : Matrix J K ℝ} (h : Thin Rᵀ d) : Thin (slot u * R)ᵀ d :=
  by simpa only [Matrix.transpose_mul,mul_one] using h.times (thin_back u)

def extend (X : Matrix I I ℝ) := (slot u)ᵀ * X * slot u

omit [Fintype J] in
lemma thin_extend {X : Matrix I I ℝ} (h : Thin X d) : Thin (extend u X) d := by
  simpa only [extend,one_mul,mul_one] using ((thin_back u).times h).times (thin_slot u)

omit [Fintype J] in
lemma extend_transpose (X : Matrix I I ℝ) : (extend u X)ᵀ = extend u Xᵀ := by
  rw [extend,extend,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.mul_assoc]

lemma extend_norm (X : Matrix I I ℝ) : ‖extend u X‖ = ‖X‖ := by
  rw [extend,preserve,slot_norm]

lemma extend_op {X : Matrix I I ℝ} {c : ℝ} (hc : 0 ≤ c) (h : Op X c) :
    Op (extend u X) c := by
  intro K _ Y
  simpa only [extend,one_mul,mul_one] using Op.trans (Op.trans
    (Op.transpose (slot_bound u) zero_le_one) zero_le_one h)
    (mul_nonneg zero_le_one hc) (slot_bound u) Y

end Padded
end Subthree.Frob
