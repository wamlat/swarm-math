import Subthree.BandLoss

/-! A scalar estimate for the product error with an explicit adjustable parameter. -/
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

lemma interpolate_entry (t u v : ℝ) :
    t * (u*v)^2 ≤ (t*u)^2 + (u^4 + v^8) := by
  nlinarith only [sq_nonneg (t*u-u*v^2),sq_nonneg (u^2-v^4),
    sq_nonneg (t*u),sq_nonneg (u^2),sq_nonneg (v^4)]

lemma product_interpolation (μ : Weights W) (R S : W → W → ℝ) (t : ℝ) :
    t * ‖encode μ μ (fun i j => R i j * S i j)‖^2 ≤
      (t * ‖encode μ μ R‖)^2 +
        (μ.avg (fun i j => R i j ^ 4) + μ.avg (fun i j => S i j ^ 8)) := by
  rw [mul_pow,encode_norm,encode_norm,Mixed.err,Mixed.err,
    ← Weights.avg_rows,← Weights.avg_rows,← Weights.avg_scale,← Weights.avg_scale,
    ← Weights.avg_add,← Weights.avg_add]
  apply μ.avg_mono
  intro i j
  rw [← mul_pow]
  exact interpolate_entry _ _ _

end Residual

end Subthree.Frob
