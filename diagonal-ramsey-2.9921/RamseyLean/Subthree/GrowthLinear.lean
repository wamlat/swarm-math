import Subthree.GrowthRowTail

/-! A deterministic threshold linear in the shorter length gives the stated upper-tail exponent. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Growth
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t n : ℝ}

open Sampling
variable {N k : ℕ} {j : Fin k → Fin N} {r : Fin k}
  {π₀ : Weights (Fin N → W)} {D B : ℝ}

lemma cap_linear (H : Ent.Restricted μ ν L u δ c)
    (hh : h ≤ a*t) (ht : 1 ≤ t) (K b : ℝ) :
    cutoff u δ c h (K*t) (b*t) ≤ cutoff u δ c a K b * t := by
  rw [cutoff,cutoff,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (div_nonneg H.param.le (by norm_num))
  linarith only [hh,mul_le_mul_of_nonneg_left ht H.const.le]

theorem high_rows (H : Ent.Restricted μ ν L u δ c) (ds : Ent.Density σ μ h)
    (hh : h ≤ a*t) (ht : 1 ≤ t) (hK : 0 ≤ K)
    (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) (exp (K*t))) (hm : ν.mean g ≤ 2) (b : ℝ) :
    σ.mean (fun i => hit (cutoff u δ c a K b*t < Ent.action ν L g i)) ≤
      3*exp (-(b*t)) := by
  apply le_trans _ (action_tail H ds (mul_nonneg hK (zero_le_one.trans ht)) hg hm (b*t))
  apply σ.mean_mono
  intro i
  by_cases hi : cutoff u δ c a K b*t < Ent.action ν L g i
  · rw [hit_one ((cap_linear H hh ht K b).trans_lt hi)]
    exact (hit_mem _).2
  rw [hit_zero hi]
  exact (hit_mem _).1


end Growth

end Subthree
