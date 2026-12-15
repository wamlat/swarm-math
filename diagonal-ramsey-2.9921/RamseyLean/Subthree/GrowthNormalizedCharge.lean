import Subthree.GrowthEscortError

/-! Bound the logarithmic column charge by its relative entropy, a constant and the tested score. -/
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

lemma rowCost_lower (ν : Weights V) (hg : ∀ y, 0 ≤ g y) :
    ν.mean g - 1 ≤ rowCost ν g := by
  have h := ν.mean_mono fun y => Ent.xlog_line (hg y) 0
  rw [Weights.mean_sub] at h
  simp only [zero_mul,exp_zero,sub_zero,Weights.mean_const] at h
  unfold rowCost
  linarith only [h]

lemma normalized_charge (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) (exp H)) (hz : ν.mean g = 1)
    (hξ : 0 ≤ ξ) (he : ξ*H ≤ 1) (hs : ξ*H^2 ≤ 1)
    (hr : 0 ≤ r) (hm : r ≤ (m:ℝ)) (hu : r*ξ = u) :
    r * log (powered ν ξ g) ≤ u * (rowCost ν g + 5) + 3 * scoreCost ν m ξ g := by
  have hp : 0 ≤ powered ν ξ g :=
    (ν.escort _).mean_nonneg fun y => Real.rpow_nonneg (hg y).1 _
  rcases hp.eq_or_lt with h|h
  · have hw := rowCost_lower ν (g := g) fun y => (hg y).1
    rw [hz,sub_self] at hw
    have ht := scoreCost_nn ν m ξ (g := g) fun y => (hg y).1
    rw [← h,log_zero,mul_zero,← hu]
    positivity
  have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hr
  have hp' := mul_le_mul_of_nonneg_left (power_mean hg hz hξ he hs) hr
  rw [← hu]
  linarith only [ht,hp',escort_error (ν := ν) hg hξ he hr hm]


end Growth

end Subthree
