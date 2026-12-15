import Subthree.WitnessHistoryBudget

/-! One-sided expansion for powers of a multiplier whose positive logarithm grows with the sample. -/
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

lemma frac_exp (hx : 0 < x) (hb : x ≤ exp H) (hξ : 0 ≤ ξ) (he : ξ*H ≤ 1) :
    exp (ξ*log x) ≤ 3 := by
  have ht := Real.log_le_log hx hb
  rw [Real.log_exp] at ht
  exact (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left ht hξ).trans he)).trans
    Real.exp_one_lt_three.le

lemma power_le_three (hx : 0 ≤ x) (hb : x ≤ exp H) (hξ : 0 ≤ ξ) (he : ξ*H ≤ 1) :
    x^(1+ξ) ≤ 3*x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,Real.zero_rpow (by positivity : 1+ξ ≠ 0)]
  rw [Real.rpow_add h,Real.rpow_one,Real.rpow_def_of_pos h,mul_comm (log x),mul_comm x]
  exact mul_le_mul_of_nonneg_right (frac_exp h hb hξ he) hx

lemma power_large (hx : 1 ≤ x) (hb : x ≤ exp H) (hξ : 0 ≤ ξ)
    (he : ξ*H ≤ 1) (hs : ξ*H^2 ≤ 1) :
    x^(1+ξ) ≤ x + ξ * Ent.xlog x + 4*ξ*x := by
  have hp := zero_lt_one.trans_le hx
  have ht := Real.log_le_log hp hb
  rw [Real.log_exp] at ht
  have hq := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg hx) ht 2) hξ).trans hs
  have h₁ : (ξ*log x)^2 ≤ ξ := by
    linarith only [mul_le_mul_of_nonneg_left hq hξ]
  have h₂ : 1 + exp (ξ*log x) ≤ 4 := by linarith only [frac_exp hp hb hξ he]
  have h₃ := (abs_le.mp (exp_remainder (ξ*log x))).2.trans
    (mul_le_mul h₁ h₂ (by positivity) hξ)
  rw [Real.rpow_add hp,Real.rpow_one,Real.rpow_def_of_pos hp,mul_comm (log x),Ent.xlog]
  linarith only [mul_le_mul_of_nonneg_left h₃ hp.le]


end Growth

end Subthree
