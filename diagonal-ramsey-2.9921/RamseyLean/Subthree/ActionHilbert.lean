import Subthree.FamilyHilbert

/-! Average an operator against a second moment using the product of its operator and Frobenius bounds. -/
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

variable {A : J → Matrix I I ℝ} {F : Matrix I I ℝ}

lemma gramMoment_two (μ : Weights W) (x : W → Vec I) :
    ‖(analysis μ x)ᵀ * analysis μ x‖^2 = gramMoment μ x 2 := by
  rw [← gram_norm,analysis_left,encode_norm,Mixed.err,gramMoment,Weights.avg_rows]

lemma operator_average {M : Matrix J I ℝ} (ha : 0 ≤ a) (ho : Op M a)
    (μ : Weights W) (x : W → Vec I) :
    μ.mean (fun i => ‖M*x i‖^2) ≤ a*‖M‖ * √(gramMoment μ x 2) := by
  rw [← analysis_norm,analysis_map,← gramMoment_two,Real.sqrt_sq (norm_nonneg _)]
  have he : ⟪Mᵀ*M,(analysis μ x)ᵀ * analysis μ x⟫ = ‖analysis μ x * Mᵀ‖^2 := by
    have hh := swap_pair (analysis μ x)ᵀ (analysis μ x)ᵀ Mᵀ Mᵀ
    simpa only [Matrix.transpose_transpose,real_inner_self_eq_norm_sq,real_inner_comm (Mᵀ*M)] using hh
  rw [← he]
  exact (inner_le _ _).trans
    (mul_le_mul_of_nonneg_right (ho.transpose ha M) (norm_nonneg _))

lemma family_average (hs : ∀ j, (A j)ᵀ = A j) (ho : Op (sumGram A) a)
    (ha : 0 ≤ a) (μ : Weights W) (x : W → Vec I) :
    μ.mean (fun i => ‖applyAll A (x i) * (applyAll A (x i))ᵀ‖^2) ≤
      a * ‖(table A)ᵀ*table A‖ * √(gramMoment μ x 4) := by
  have he := operator_average ha (family_op hs ho ha) μ (liftTwo x)
  have hh (i : W) : ‖liftFamily A * liftTwo x i‖ =
      ‖applyAll A (x i) * (applyAll A (x i))ᵀ‖ := by
    rw [← flat_norm (Equiv.refl _) (liftFamily A * _)]
    exact congrArg (fun M => ‖M‖) (lift_dyad A (x i))
  simpa only [hh,lift_norm,gramMoment,lift_kernel,← pow_mul,show 2*2 = 4 from rfl] using he


end Residual

end Subthree.Frob
