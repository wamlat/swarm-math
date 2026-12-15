import Subthree.RecoveryGapLow

/-! Scalar identities for the two blocks involving moments above order two. -/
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

lemma mean_cross (μ : Weights W) (x y : W → ℝ) (c t : ℝ) :
    μ.mean (fun w => t * x w * (1/√2 * (t * y w - c))) =
    (1/√2) * (t^2 * μ.mean (fun w => x w * y w) - t * μ.mean x * c) := by
  rw [← μ.mean_scale t x,← Weights.mean_right,← Weights.mean_scale,← Weights.mean_sub,
    ← Weights.mean_scale]
  congr 1
  funext w
  ring

lemma mean_centered {x y : W → ℝ} {c d : ℝ} (ht : 0 < t)
    (hx : μ.mean x = t⁻¹*c) (hy : μ.mean y = t⁻¹*d) :
    μ.mean (fun w => 1/√2 * (t * x w - c) * (1/√2 * (t * y w - d))) =
    (t^2 * μ.mean (fun w => x w * y w) - c*d)/2 := by
  have he (w : W) :
      1/√2 * (t * x w - c) * (1/√2 * (t * y w - d)) =
        (1/2) * ((t^2 * (x w * y w) - t*d * x w) - t*c * y w + c*d) := by
    rw [mul_mul_mul_comm,mul_one_div,div_div,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  simp only [he,Weights.mean_scale,Weights.mean_add,Weights.mean_sub,Weights.mean_const,hx,hy]
  field_simp
  ring

end Subthree.Frob.Residual.Retain
