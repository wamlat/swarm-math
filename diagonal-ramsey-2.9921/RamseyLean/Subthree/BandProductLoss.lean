import Subthree.ProductInterpolation

/-! Uniform error control for the product kernel after compression. -/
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

lemma product_loss (h : D.Cut n t F) (hp : Prior μ x n d b a C) :
    t * ‖encode μ μ D.N - encode μ μ (D.product (projected x F))‖^2 ≤
      (b^2*‖encode μ μ D.N‖)^2 + (gramMoment μ x 4 + gramMoment μ x 16) := by
  rw [← encode_sub]
  simp only [N,product,← sub_mul]
  apply (product_interpolation μ (fun i j => kernel x i j - projected x F i j)
    (kernel D.z) t).trans
  apply add_le_add
  · have ht := h.level
    apply pow_le_pow_left₀ (by positivity)
    rw [encode_sub]
    exact D.loss_bound h hp
  exact add_le_add (lost_moments h.projection 4) (D.moments 8)

end Band

end Residual

end Subthree.Frob
