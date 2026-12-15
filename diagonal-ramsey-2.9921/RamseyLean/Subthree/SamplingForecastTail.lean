import Subthree.SamplingUpper

/-! Exponential upper tests at scale n give an exceptional upper tail for the forecast at half the block tolerance. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

variable {f : V → ℝ} {B h : ℝ}
  {τ : Fin k → (Fin k → V) → Weights V} {S : Finset (Fin k)}

lemma upper_mass (hf : Bulk.Cap μ f a B h) (ha : 0 < a) (t : ℝ) :
    μ.mean (fun y => hit (t < f y)) ≤ exp (h - a*t/B) := by
  have hx (y : V) : hit (t < f y) ≤ exp (h - a*t/B)*Bulk.excess a B h f y := by
    by_cases hy : t < f y
    · rw [hit_one hy,Bulk.excess,← Real.exp_add,Real.one_le_exp_iff]
      linarith only [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.le ha.le)
        hf.pos.le]
    rw [hit_zero hy]
    exact mul_nonneg (exp_pos _).le (exp_pos _).le
  apply (μ.mean_mono hx).trans
  rw [Weights.mean_scale]
  exact mul_le_of_le_one_right (exp_pos _).le hf.unit

open Rates

def forecastError (H : ℕ → ℝ) (B : ℝ) (n : ℕ) :=
  exp (H n - n*(eps n^2/2)/B)

lemma forecast_tiny {H : ℕ → ℝ} (hh : Degree H (1/2)) (hb : 0 < B) :
    Tiny (forecastError H B) := by
  apply Tiny.of_bound
  intro A
  have hs := hh.add (((Slow.constant A).mul rounds_slow).degree.weaken (by norm_num))
  have ht := Bulk.threshold (hs.right (Slow.constant (2*B))) (by decide : 2 < 50)
  filter_upwards [ht] with n hn
  refine ⟨(exp_pos _).le,Real.exp_le_exp.mpr ?_⟩
  change (H n + A*(rounds n:ℝ))*(2*B) ≤ n*eps n ^ 2 at hn
  rw [sub_le_comm,sub_neg_eq_add,le_div_iff₀ hb]
  linarith only [hn]


end Sampling

end Subthree
