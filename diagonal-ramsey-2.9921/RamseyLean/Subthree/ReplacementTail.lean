import Subthree.DampedProjection

/-! Uniform exponential moment for the replacement term from the column tests. -/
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

variable {τ γ : ℝ}

lemma replacement_tail (h : Weighted.Tests ν μ (Weighted.flip T) a C)
    (hτ : 0 < τ) (hr : 4*γ*τ^2 ≤ a) (hR : ∀ i j, |R i j| ≤ τ) (i : W) :
    ν.mean (fun y => exp (2*γ*|2*τ*Weighted.comp μ R T i y|)) ≤ C := by
  let g (j : W) := τ⁻¹ * R i j
  have hg (j : W) : |g j| ≤ 1 := by
    rw [show g j = τ⁻¹*R i j from rfl,abs_mul,abs_of_pos (inv_pos.mpr hτ),
      inv_mul_le_iff₀ hτ,mul_one]
    exact hR i j
  have he (y : V) : Weighted.comp μ R T i y = τ * Ent.action μ (Weighted.flip T) g y := by
    simp only [Weighted.comp,Ent.action,g,Weighted.flip,← Weights.mean_scale]
    apply congrArg μ.mean
    funext j
    field_simp
  apply le_trans _ (h g hg)
  apply ν.mean_mono
  intro y
  rw [he,Real.exp_le_exp,abs_mul,abs_mul τ,abs_of_pos (by positivity : 0 < 2*τ),abs_of_pos hτ]
  apply le_trans _ (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
  exact le_of_eq (by ring)


end Residual

end Subthree.Frob
