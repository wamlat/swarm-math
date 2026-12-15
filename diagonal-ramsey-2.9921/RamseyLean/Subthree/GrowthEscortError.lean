import Subthree.GrowthPowerMean

/-! The absolute escort score tested against the original multiplier controls the entire change of law. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Growth
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t n : ℝ}

open Frob.Residual Frob.Residual.Pivot Rates

variable {x ξ H r : ℝ} {m : ℕ}

def scoreCost (ν : Weights V) (m : ℕ) (ξ : ℝ) (g : V → ℝ) :=
  ν.mean fun y => g y * |score ν m ξ y|

lemma scoreCost_nn (ν : Weights V) (m : ℕ) (ξ : ℝ) (hg : ∀ y, 0 ≤ g y) :
    0 ≤ scoreCost ν m ξ g :=
  ν.mean_nonneg fun y => mul_nonneg (hg y) (abs_nonneg _)

lemma escort_error (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) (exp H))
    (hξ : 0 ≤ ξ) (he : ξ*H ≤ 1) (hr : 0 ≤ r) (hm : r ≤ (m:ℝ)) :
    r * (powered ν ξ g - ν.mean (fun y => g y ^ (1+ξ))) ≤ 3 * scoreCost ν m ξ g := by
  have hn := scoreCost_nn ν m ξ (g := g) fun y => (hg y).1
  rcases le_total (powered ν ξ g) (ν.mean fun y => g y ^ (1+ξ)) with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr h)).trans (by positivity)
  apply (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h)).trans
  unfold powered scoreCost
  rw [← score_integral ν m hξ,← Weights.mean_scale]
  apply ν.mean_mono
  intro y
  have hp := (hg y).1
  apply (mul_le_mul (le_abs_self (score ν m ξ y)) (power_le_three hp (hg y).2 hξ he)
    (Real.rpow_nonneg hp _) (abs_nonneg _)).trans_eq
  ring


end Growth

end Subthree
