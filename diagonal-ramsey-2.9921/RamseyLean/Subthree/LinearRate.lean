import Subthree.LinearDistance

/-! A quantitative decay rate for the normalized linear correction. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

omit [DecidableEq I] in
lemma projected_norm (hf : IsProj F) :
    ‖encode μ μ (projected x F)‖ ≤ √(gramMoment μ x 2) := by
  apply Real.le_sqrt_of_sq_le
  rw [encode_norm,Mixed.err,← Weights.avg_rows]
  exact compressed_moments hf.bound μ x 2

lemma error_rate (h : D.Cut n t F) (ht : 1 ≤ t) (hp : Prior μ x n d b a C) :
    √t * D.error F ≤
      √((b^2 * ‖encode μ μ D.N‖)^2 + (gramMoment μ x 4 + gramMoment μ x 16)) *
        √(gramMoment μ x 2) + b^2 * ‖encode μ μ D.N‖^2 := by
  rw [error,mul_add,← mul_assoc,mul_left_comm (√t) ‖encode μ μ D.N‖]
  apply add_le_add
  · apply mul_le_mul _ (projected_norm h.projection) (norm_nonneg _) (Real.sqrt_nonneg _)
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt h.level.le,norm_sub_rev]
    exact D.product_loss h hp
  rw [norm_sub_rev]
  apply le_trans _ (show ‖encode μ μ D.N‖ * (b^2 * ‖encode μ μ D.N‖) ≤
      b^2 * ‖encode μ μ D.N‖^2 by exact le_of_eq (by ring))
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_trans _ (D.loss_bound h hp)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨h.level.le,by nlinarith only [ht]⟩) (norm_nonneg _)


end Band

end Residual

end Subthree.Frob
