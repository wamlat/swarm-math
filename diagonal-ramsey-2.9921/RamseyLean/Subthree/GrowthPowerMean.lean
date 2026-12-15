import Subthree.GrowthPowerLarge

/-! At small values use the unit entropy bound, then integrate the expansion at mean one. -/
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

lemma power_all (hx : 0 ≤ x) (hb : x ≤ exp H) (hξ : 0 ≤ ξ)
    (he : ξ*H ≤ 1) (hs : ξ*H^2 ≤ 1) :
    x^(1+ξ) ≤ x + ξ * Ent.xlog x + 4*ξ*x + ξ := by
  rcases le_total 1 x with h|h
  · exact (power_large h hb hξ he hs).trans (le_add_of_nonneg_right hξ)
  have hl := (abs_le.mp (Sampling.xlog_unit ⟨hx,h⟩)).1
  have ht : x^(1+ξ) ≤ x := by
    rcases hx.eq_or_lt with ha|ha
    · simp [← ha,Real.zero_rpow (by positivity : 1+ξ ≠ 0)]
    rw [Real.rpow_add ha,Real.rpow_one]
    exact mul_le_of_le_one_right hx (Real.rpow_le_one hx h hξ)
  linarith only [ht,mul_le_mul_of_nonneg_left hl hξ,mul_nonneg hξ hx]

lemma power_mean (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) (exp H)) (hz : ν.mean g = 1)
    (hξ : 0 ≤ ξ) (he : ξ*H ≤ 1) (hs : ξ*H^2 ≤ 1) :
    ν.mean (fun y => g y ^ (1+ξ)) ≤ 1 + ξ * rowCost ν g + 5*ξ := by
  have ht := ν.mean_mono fun y => power_all (hg y).1 (hg y).2 hξ he hs
  simp only [Weights.mean_add,Weights.mean_scale,Weights.mean_const,hz] at ht
  unfold rowCost
  linarith only [ht]


end Growth

end Subthree
