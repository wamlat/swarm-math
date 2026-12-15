import Subthree.ListInsertions

/-! Inserting unused coordinates costs nothing in trace norm.
Only the size of the original label set occurs when converting
a Frobenius estimate. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq J]
  {μ : Weights W} {n k m : ℕ} {C D : ℝ}

lemma extend_nuclear (u : I ↪ J) (X : Matrix I I ℝ) :
    nuclear (extend u X) ≤ nuclear X := by
  apply nuclear_le
  intro Y hy
  rw [extend,move_right,move_left,Matrix.transpose_transpose,← Matrix.mul_assoc]
  apply (le_abs_self _).trans
  apply trace_unit
  intro K _ Z
  simpa only [mul_one] using Op.trans (Op.trans (slot_bound u) zero_le_one hy)
    (mul_nonneg zero_le_one zero_le_one) (Op.transpose (slot_bound u) zero_le_one) Z

omit [Fintype J] in
lemma extend_gram (u : I ↪ J) (X : Matrix W I ℝ) (R : Matrix I I ℝ) (a : ℝ) :
    a • ((X*slot u)ᵀ * (X*slot u)) - extend u R = extend u (a • (Xᵀ*X)-R) := by
  rw [extend,extend,Matrix.transpose_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

lemma nuclear_card (X : Matrix I I ℝ) (h : Fintype.card I ≤ k*n^2) :
    nuclear X ≤ ‖X‖ * (√(k:ℝ) * (n:ℝ)) := by
  classical
  have hb := factor_nuclear X (1 : Matrix I I ℝ)
  rw [Matrix.transpose_one,Matrix.mul_one] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [← gram_columns,Matrix.transpose_one,Matrix.one_mul,Matrix.trace_one,
    mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact_mod_cast h

lemma gram_nuclear (X : Matrix W I ℝ) (a : ℝ) (ha : 0 ≤ a) :
    nuclear (a • (Xᵀ*X)) ≤ a * ‖X‖^2 := by
  apply (nuclear_smul a _).trans
  rw [abs_of_nonneg ha,sq]
  apply mul_le_mul_of_nonneg_left _ ha
  simpa only [Matrix.transpose_transpose,Matrix.frobenius_norm_transpose] using
    factor_nuclear Xᵀ Xᵀ

end Padded
end Subthree.Frob
