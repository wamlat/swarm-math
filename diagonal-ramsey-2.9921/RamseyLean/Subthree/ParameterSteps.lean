import Subthree.MassPrice

/-! First choose the step for a fixed tail rate, then take a large power and a small upper endpoint. -/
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

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}
variable {δ B M : ℝ}

lemma choose_step (hg : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ 4*ε ≤ γ ∧ ε*(9*(tailBudget+exp 1)+tailBudget) ≤ γ^2 := by
  have hb : 0 < tailBudget := by unfold tailBudget; positivity
  let q := 9*(tailBudget+exp 1)+tailBudget
  have hq : 0 < q := by unfold q; positivity
  refine ⟨min (γ/4) (γ^2/q),by positivity,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp (min_le_left _ _)
  exact (le_div_iff₀ hq).mp (min_le_right _ _)

lemma choose_endpoint (hτ : 0 < τ) (hb : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ interpolationScale τ B*(2*τ^2*B*δ) ≤ 1/2 := by
  have hm := scale_positive τ B
  refine ⟨(1/2)/(interpolationScale τ B*(2*τ^2*B)),by positivity,?_⟩
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]

lemma choose_test_level (τ : ℝ) (he : 0 < ε) (a : ℝ) :
    ∃ t : ℝ, 1 ≤ t ∧ a ≤ t ∧ (τ^2+1)*B*t⁻¹ ≤ 1 ∧ τ^2*B*t⁻¹ ≤ ε ∧
      interpolationScale τ B*((2*τ^4+τ^2)*B*t⁻¹) ≤ 1/2 ∧ τ*B ≤ √t := by
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop a,
    eventually_ge_atTop ((τ^2+1)*B),eventually_ge_atTop (τ^2*B/ε),
    eventually_ge_atTop (2*interpolationScale τ B*((2*τ^4+τ^2)*B)),
    eventually_ge_atTop ((τ*B)^2)] with t ht hl hs hu hm hr
  have hp := zero_lt_one.trans_le ht
  refine ⟨ht,hl,?_,?_,?_,Real.le_sqrt_of_sq_le hr⟩
  · rw [← div_eq_mul_inv,div_le_iff₀ hp,one_mul]
    exact hs
  · rw [← div_eq_mul_inv,div_le_iff₀ hp,mul_comm ε]
    exact (div_le_iff₀ he).mp hu
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ hp]
  linarith only [hm]

end Band

end Residual

end Subthree.Frob
