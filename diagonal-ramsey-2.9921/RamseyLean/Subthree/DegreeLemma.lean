import Subthree.TrimMatrix

/-! The common cutoff for both orientations in the degree lemma of §8.
The energy estimate tends to zero with the upper threshold. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Weighted Finset

namespace Labels
variable {W I J : Type} [Fintype W] {μ : Weights W}
  {n k m : ℕ} {C D : ℝ} {f : W → I → ℝ} {h : W → J → ℝ}

open scoped Topology

def unitCost (C D : ℝ) := (C+5)/speed D

def cutoff (C D : ℝ) (n : ℕ) :=
  (1+max (unitCost C D) (unitCost D C)) * ((1+log n)/(n:ℝ))

lemma unit_cost_pos (hc : 0 < C) (hd : 0 < D) : 0 < unitCost C D :=
  div_pos (by positivity) (speed_pos hd)

lemma cutoff_pos (hc : 0 < C) (hd : 0 < D) (hn : 0 < n) : 0 < cutoff C D n := by
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have h := unit_cost_pos hc hd
  unfold cutoff
  positivity

lemma cutoff_swap (C D : ℝ) (n : ℕ) : cutoff C D n = cutoff D C n := by
  unfold cutoff; rw [max_comm]

lemma cost_lt (hc : 0 < C) (hd : 0 < D) (hn : 0 < n) :
    shortCost n C D < n * cutoff C D n := by
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold cutoff
  rw [mul_left_comm (n:ℝ),mul_div_cancel₀ _ hp.ne']
  apply lt_of_le_of_lt (b := unitCost C D * (1+log n))
  · unfold unitCost shortCost
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (speed_pos hd).le
    nlinarith only [hc,hl]
  apply mul_lt_mul_of_pos_right _ (by positivity)
  exact (le_max_left _ _).trans_lt (lt_one_add _)

theorem cutoff_limit (C D : ℝ) : Tendsto (cutoff C D) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,add_zero,pow_one] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hn
  unfold cutoff
  simp_rw [add_div]
  simpa only [zero_add,mul_zero] using
    ((hn.const_div_atTop 1).add hl).const_mul (1+max (unitCost C D) (unitCost D C))

theorem energy_limit (k : ℕ) (C D : ℝ) :
    Tendsto (fun δ => 6 * jointCost k C D * δ * ell δ) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fun δ : ℝ => δ - δ*log δ) :=
    continuous_id.sub Real.continuous_mul_log
  have hi := (h.const_mul (6*jointCost k C D)).tendsto 0
  simpa only [ell,mul_assoc,mul_sub,mul_one,zero_mul,sub_zero,mul_zero] using hi

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem Family.degree_estimates (hf : Family μ f n k C) (hh : Family μ h n m D)
    {δ : ℝ} (ho : cutoff C D n ≤ δ) (hu : δ ≤ 1) :
    let M := joint μ n f h
    (∀ l, (high (M l) (cutoff C D n)).card < n) ∧
    (∀ q, (high (turn M q) (cutoff C D n)).card < n) ∧
    medium M (cutoff C D n) δ / (n:ℝ)^2 ≤ 6*jointCost k C D*δ*ell δ ∧
    Trimmed M (trim M δ (height C D) (height D C)) δ (height C D * ell δ)
      (height D C * ell δ) (C*(n*δ)) := by
  have hp := cutoff_pos hf.constant hh.constant hf.power
  have hs := cost_lt hf.constant hh.constant hf.power
  have hr := cost_lt hh.constant hf.constant hf.power
  rw [cutoff_swap D C] at hr
  have hm := mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg (α := ℝ) n)
  refine ⟨fun l => hf.degree hh l hs,?_,hf.intermediate hh hp hs ho hu,
    hf.trim_both hh (hp.trans_le ho) hu (hs.trans_le hm) (hr.trans_le hm)⟩
  rw [turn_joint]
  exact fun l => hh.degree hf l hr

end Labels
end Subthree
