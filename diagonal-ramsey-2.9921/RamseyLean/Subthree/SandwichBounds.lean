import Subthree.CappedApprox

/-! Estimates for inserting a coefficient operator between two
rectangular factors. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma gram_right (A : Matrix I J ℝ) {D : Matrix J K ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hd : Op D c) : ‖(A*D)ᵀ*(A*D)‖ ≤ c^2*‖Aᵀ*A‖ := by
  rw [Matrix.transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Dᵀ,
    sq,mul_assoc]
  exact (Op.right hd hc _).trans (mul_le_mul_of_nonneg_left (Op.transpose hd hc _) hc)

lemma gram_left (A : Matrix I J ℝ) {D : Matrix K I ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hd : Op D c) : ‖(D*A)ᵀ*(D*A)‖ ≤ c^2*‖Aᵀ*A‖ := by
  have h := gram_right Aᵀ hc (Op.transpose hd hc)
  rw [← Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_transpose,
    gram_norm,gram_norm] at h
  exact h

lemma sandwich_norm (S : Matrix I J ℝ) (T : Matrix K L ℝ) {D : Matrix J L ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hd : Op D c) :
    ‖S*D*Tᵀ‖ ≤ c * √(‖Sᵀ*S‖*‖Tᵀ*T‖) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_assoc]
  exact (cross_bound _ _).trans (mul_le_mul_of_nonneg_right
    (gram_right S hc hd) (norm_nonneg _))

lemma sandwich_op_cost (S : Matrix I J ℝ) (T : Matrix K L ℝ) {D : Matrix J L ℝ}
    {c : ℝ} (hd : Op D c) (hc : 0 ≤ c) :
    nuclear (S*D*Tᵀ) ≤ c * (‖S‖*‖T‖) := by
  rw [← mul_assoc]
  exact (factor_nuclear _ _).trans (mul_le_mul_of_nonneg_right (Op.right hd hc _) (norm_nonneg _))

theorem sandwich_cost (S : Matrix I J ℝ) (T : Matrix K L ℝ) (D : Matrix J L ℝ) :
    nuclear (S*D*Tᵀ) ≤ ‖D‖ * √(‖Sᵀ*S‖*‖Tᵀ*T‖) := by
  apply nuclear_le
  intro X hx
  rw [move_right,Matrix.transpose_transpose,move_left]
  apply (inner_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := sandwich_norm Sᵀ Tᵀ zero_le_one hx
  rw [Matrix.transpose_transpose,Matrix.transpose_transpose,gram_norm,gram_norm,one_mul,
    Matrix.mul_assoc] at h
  exact h

end Subthree.Frob
