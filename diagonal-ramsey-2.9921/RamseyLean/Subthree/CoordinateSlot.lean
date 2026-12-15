import Subthree.ComplementTests

/-! Insert coordinates into any larger ambient space. The
transpose removes the padding and both maps are contractions. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable [DecidableEq J] (e : I ↪ J)

def slot : Matrix I J ℝ := Matrix.of fun l j => if e l = j then (1:ℝ) else 0

omit [Fintype I] [Fintype K] in
lemma sample (X : Matrix J K ℝ) (l : I) (k : K) : (slot e * X) l k = X (e l) k := by
  simp [Matrix.mul_apply,slot]

omit [Fintype I] in
lemma cancel [DecidableEq I] : slot e * (slot e)ᵀ = 1 := by
  ext i j
  rw [sample,Matrix.transpose_apply,Matrix.one_apply]
  simp [slot,eq_comm]

omit [Fintype J] [Fintype K] in
lemma read (X : Matrix K I ℝ) (k : K) (l : I) : (X*slot e) k (e l) = X k l := by
  classical
  simp [Matrix.mul_apply,slot,e.injective.eq_iff]

omit [Fintype J] [Fintype K] in
lemma outside (X : Matrix K I ℝ) (k : K) {j : J} (h : ∀ i, e i ≠ j) :
    (X*slot e) k j = 0 := by
  simp [Matrix.mul_apply,slot,h]

lemma slot_norm (X : Matrix I K ℝ) : ‖(slot e)ᵀ*X‖ = ‖X‖ := by
  classical
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
    move_left,Matrix.transpose_transpose,← Matrix.mul_assoc,cancel e,Matrix.one_mul,
    real_inner_self_eq_norm_sq]

lemma slot_bound : Op (slot e) 1 := by
  have h : Op (slot e)ᵀ 1 := by
    intro K _ X
    rw [slot_norm,one_mul]
  intro K _ X
  simpa only [Matrix.transpose_transpose] using h.transpose zero_le_one X

lemma preserve (X : Matrix K I ℝ) : ‖X*slot e‖ = ‖X‖ := by
  rw [← Matrix.frobenius_norm_transpose (X*slot e),Matrix.transpose_mul,slot_norm,
    Matrix.frobenius_norm_transpose]

omit [Fintype K] [Fintype L] in
lemma kernel (X : Matrix K I ℝ) (Y : Matrix L I ℝ) :
    (X*slot e)*(Y*slot e)ᵀ = X*Yᵀ := by
  classical
  rw [Matrix.transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc X,cancel e,Matrix.mul_one]

end Padded
end Subthree.Frob
