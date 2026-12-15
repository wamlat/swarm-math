import Subthree.GrowthUnitEntropy

/-! A uniform one-sided charge bound for unnormalized growing products, using only the absolute escort score. -/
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

lemma unit_score (hg : ∀ y, 0 ≤ g y) (hk : 2 ≤ K) (hz : K * |ν.mean g - 1| ≤ 1) :
    scoreCost ν m ξ (unit ν g) ≤ 2 * scoreCost ν m ξ g := by
  unfold scoreCost
  rw [← Weights.mean_scale]
  apply ν.mean_mono
  intro y
  have ht := near_div (near_range hk hz).1 (g y)
  rw [abs_of_nonneg (hg y)] at ht
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ht) (abs_nonneg _)

theorem charge_bound (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) (exp (a*K)))
    (ha : 0 ≤ a) (hk : 2 ≤ K) (hz : K * |ν.mean g - 1| ≤ 1)
    (hξ : 0 ≤ ξ) (he : ξ*((a+1)*K) ≤ 1) (hs : ξ*((a+1)*K)^2 ≤ 1)
    (hr : 0 ≤ r) (hm : r ≤ (m:ℝ)) (hu : r*ξ = u) :
    logCost ν r ξ g ≤ u * (rowCost ν g + a + 7) + 6 * scoreCost ν m ξ g := by
  have hp : 0 < ν.mean g := (by norm_num : (0:ℝ) < 1/2).trans_le (near_range hk hz).1
  apply (normalized_charge (unit_bound hg hk hz) (unit_mean hp) hξ he hs hr hm hu).trans
  have hn : 0 ≤ u := hu ▸ mul_nonneg hr hξ
  have ht := unit_score (m := m) (ξ := ξ) (g := g) (fun y => (hg y).1) hk hz
  linarith only [ht,mul_le_mul_of_nonneg_left (unit_entropy hg ha hk hz) hn]


end Growth

end Subthree
