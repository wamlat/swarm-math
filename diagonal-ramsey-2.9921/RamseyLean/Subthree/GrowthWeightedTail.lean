import Subthree.WitnessActionCap

/-! Combine two exceptional sets and bound the expected excess under weights that may depend on both stages. -/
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

variable {Q : W → V → ℝ} {F : W → Prop}

lemma two_stage {S : W → V → Prop} (he : μ.mean (fun i => hit (F i)) ≤ a)
    (hb : 0 ≤ b) (hs : ∀ i, ¬ F i → ν.mean (fun y => hit (S i y)) ≤ b) :
    risk μ ν S ≤ a+b := by
  have h (i) : ν.mean (fun y => hit (S i y)) ≤ hit (F i) + b := by
    by_cases hi : F i
    · rw [hit_one hi]
      exact (ν.mean_le fun y => (hit_mem _).2).trans (le_add_of_nonneg_right hb)
    rw [hit_zero hi,zero_add]
    exact hs _ hi
  apply (μ.mean_mono h).trans
  rw [Weights.mean_add,Weights.mean_const]
  exact add_le_add he le_rfl

lemma weighted_tail (hQ : ∀ i y, Q i y ∈ Set.Icc (0:ℝ) K)
    (ht : 0 ≤ t) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hx : ∀ i y, |X i y| ≤ D)
    (he : risk μ ν (fun i y => t < X i y) ≤ a) :
    (μ.mean fun i => ν.mean fun y => Q i y * max (X i y-t) 0) ≤ K*D*a := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (mul_nonneg hK hD))
  rw [risk,← Weights.mean_scale]
  apply μ.mean_mono
  intro i
  rw [← Weights.mean_scale]
  apply ν.mean_mono
  intro y
  by_cases hy : t < X i y
  · rw [hit_one hy,mul_one,max_eq_left (sub_nonneg.mpr hy.le)]
    exact mul_le_mul (hQ i y).2 ((sub_le_self _ ht).trans (le_of_abs_le (hx i y)))
      (sub_nonneg.mpr hy.le) hK
  rw [hit_zero hy,mul_zero,max_eq_right (sub_nonpos.mpr (le_of_not_gt hy)),mul_zero]


end Growth

end Subthree
