import Subthree.RecoveryEnergy

/-! Frobenius bounds for the product of the bias and the centering matrix. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}
open Localize (whitening retained white_covariance whitening_op Isotropic multiplier)

lemma bias_product (x : Vec J) (P : Matrix I I ℝ) :
    ‖x * (Quad.vectorize P)ᵀ‖^2 = ‖x‖^2 * ‖P‖^2 := by
  rw [← Quad.vectorize_norm P,norm_square,squares,squares]
  simp only [Matrix.mul_apply,Fintype.sum_unique,transpose_apply,mul_pow,
    ← Finset.mul_sum,← Finset.sum_mul]

lemma sq_error_matrix (X Y : Matrix I J ℝ) : ‖X-Y‖^2 ≤ 2*‖X‖^2 + 2*‖Y‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
  nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]

lemma cross_error (hn : 0 < n) (x : Vec J) (M : Matrix J (I × I) ℝ)
    (hp : ‖P‖^2 ≤ b*n) :
    ‖(1/√2) • (n • M - √n • (x * (Quad.vectorize P)ᵀ))‖^2 ≤
      n^2 * (‖M‖^2 + b*‖x‖^2) := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  apply (mul_le_mul_of_nonneg_left (sq_error_matrix _ _) (by positivity)).trans
  rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs,Real.sq_sqrt hn.le,bias_product]
  linarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ n * ‖x‖^2)]

end Subthree.Frob.Residual.Retain
