import Subthree.WitnessDiscardCost

/-! A uniform lower bound for the exact row multiplier on the retained action range. -/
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

lemma lower_log {z : ℝ} (hz : -(1/2) ≤ z) :
    z - 2*z^2 ≤ log (1+z) := by
  have hp : 0 < 1+z := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have hu := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul,inv_mul_cancel₀ hp.ne'] at hu
  apply le_of_mul_le_mul_right _ hp
  linarith only [hu,mul_le_mul_of_nonneg_right hz (sq_nonneg z)]

lemma local_bump {m : ℕ} (hm : 16 ≤ (m:ℝ)) (ht : t^2 ≤ 4*m) :
    exp (t-8) ≤ bump m t := by
  have hp : 0 < (m:ℝ) := by linarith
  have hz : -(1/2) ≤ t/m := by
    rw [le_div_iff₀ hp]
    linarith only [ht,sq_nonneg (t+8),hm]
  have hy : 0 < 1+t/m := by linarith only [hz]
  rw [bump,max_eq_left hy.le,← Real.exp_log (pow_pos hy m),Real.log_pow,Real.exp_le_exp]
  apply le_trans _ (mul_le_mul_of_nonneg_left (lower_log hz) hp.le)
  field_simp
  linarith only [ht]

lemma eps_sqr {m : ℕ} (hm : 0 < m) (ht : eps m * |t| ≤ 2) :
    t^2 ≤ 4*m := by
  have hp := eps_pos hm
  have h₁ := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,sq_abs] at h₁
  have h₂ : 1 ≤ (m:ℝ) * eps m ^ 2 :=
    (eps_n hm).symm.le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp.le (eps_le hm) (by decide)) (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  linarith only [h₁,h₂]


end Growth

end Subthree
