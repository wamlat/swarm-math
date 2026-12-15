import Subthree.AmplifiedSignal

/-! The cost of contracting an input is bounded by the two norms of the map and the Frobenius norm of the input covariance. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

lemma covariance_norm (μ : Weights W) (x : W → Vec I) :
    ‖(analysis μ x)ᵀ * analysis μ x‖^2 = gramMoment μ x 2 := by
  rw [← gram_norm,analysis_left,encode_norm,gramMoment,Mixed.err,Weights.avg_rows]

lemma image_energy {A : Matrix J I ℝ} (ha : Op A K₁) (hk : 0 ≤ K₁)
    (hf : ‖A‖ ≤ M) (hd : 0 ≤ D) (hx : gramMoment μ x 2 ≤ D^2) :
    μ.mean (fun i => ‖A*x i‖^2) ≤ K₁*M*D := by
  have hA : ‖Aᵀ*A‖ ≤ K₁*M :=
    (Op.transpose ha hk A).trans (mul_le_mul_of_nonneg_left hf hk)
  have hX : ‖(analysis μ x)ᵀ * analysis μ x‖ ≤ D :=
    le_of_sq_le_sq ((covariance_norm μ x).le.trans hx) hd
  rw [← analysis_norm,analysis_map,cross,real_inner_comm]
  exact (inner_le _ _).trans (mul_le_mul hA hX (norm_nonneg _) ((norm_nonneg _).trans hA))

lemma product_second (hx : Bounds μ x n D) (hy : Bounds μ y n D) :
    gramMoment μ (productRows x y) 2 ≤ D^2 := by
  simp only [gramMoment,product_kernel]
  exact fourth_product hx.fourth hy.fourth

end Localize

end Residual

end Subthree.Frob
