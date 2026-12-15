import Subthree.SlowGrowth

/-! Error calculus for slow partition sizes and rapid prediction errors. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ}

lemma Slow.div_nat (hf : Slow f) : Rapid (fun n => f n / n) := by
  intro d
  have h := ((slow_ell.pow d).mul hf) 1 one_pos
  simpa only [Real.rpow_one,mul_div_assoc] using h

lemma Slow.inv_penalty (hf : Slow f) : Slow (fun n => f n / penalty n) := by
  simpa only [penalty,Real.exp_neg,div_inv_eq_mul] using hf.mul slow_exp_root

lemma Rapid.zero (hf : Rapid f) : Tendsto f atTop (𝓝 0) := by
  simpa only [pow_zero,one_mul] using hf 0

lemma Rapid.add (hf : Rapid f) (hg : Rapid g) : Rapid (fun n => f n + g n) := by
  intro d
  simpa only [mul_add,add_zero] using (hf d).add (hg d)

lemma Rapid.sub (hf : Rapid f) (hg : Rapid g) : Rapid (fun n => f n - g n) := by
  intro d
  simpa only [mul_sub,sub_zero] using (hf d).sub (hg d)

lemma Rapid.const (hf : Rapid f) (c : ℝ) : Rapid (fun n => c*f n) := by
  intro d
  simpa only [mul_left_comm _ c,mul_zero] using (hf d).const_mul c

lemma Rapid.right (hf : Rapid f) (c : ℝ) : Rapid (fun n => f n*c) := by
  simpa only [mul_comm c] using hf.const c

lemma Rapid.mul_ell (hf : Rapid f) : Rapid (fun n => ell n*f n) := by
  intro d
  simpa only [pow_succ,mul_assoc] using hf (d+1)

lemma Rapid.smaller (hg : Rapid g) (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ g n) : Rapid f := by
  intro d
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg d)
  · filter_upwards [h] with n hn using mul_nonneg (pow_nonneg (ell_pos n).le _) hn.1
  filter_upwards [h] with n hn using mul_le_mul_of_nonneg_left hn.2 (pow_nonneg (ell_pos n).le _)

lemma Rapid.congr (hf : Rapid f) (he : f =ᶠ[atTop] g) : Rapid g := by
  intro d
  apply (hf d).congr'
  filter_upwards [he] with n hn using congrArg (fun x => (ell n)^d * x) hn

lemma Rapid.sqrt (hf : Rapid f) : Rapid (fun n => √(f n)) := by
  intro d
  have h := (hf (2*d)).sqrt
  rw [Real.sqrt_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [Real.sqrt_mul (pow_nonneg (ell_pos n).le _),mul_comm 2 d,pow_mul,
      Real.sqrt_sq (pow_nonneg (ell_pos n).le _)]

lemma Rapid.abs (hf : Rapid f) : Rapid (fun n => |f n|) := by
  intro d
  have h := (hf d).abs
  rw [abs_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [abs_mul,abs_of_pos (pow_pos (ell_pos n) d)]

lemma log_nn (n : ℕ) : 0 ≤ log n := by
  have h := ell_one n
  unfold ell at h
  linarith only [h]

lemma slow_log : Slow (fun n : ℕ => log n) :=
  slow_ell.smaller (Eventually.of_forall fun n =>
    ⟨log_nn n,le_add_of_nonneg_left zero_le_one⟩)

lemma Rapid.mul_log (hf : Rapid f) : Rapid (fun n : ℕ => log n*f n) := by
  apply (hf.mul_ell.sub hf).congr
  exact Eventually.of_forall fun n => by unfold ell; ring

lemma Rapid.mul_log_bound (hf : Rapid f) {K : ℝ} (hh : ∀ᶠ n in atTop, |g n| ≤ K * ell n) :
    Rapid (fun n => g n*f n) := by
  have he : Rapid (fun n => |g n*f n|) := by
    apply (hf.abs.mul_ell.const K).smaller
    filter_upwards [hh] with n hn
    rw [abs_mul,← mul_assoc]
    exact ⟨mul_nonneg (abs_nonneg _) (abs_nonneg _),
      mul_le_mul_of_nonneg_right hn (abs_nonneg _)⟩
  intro d
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  apply (he d).congr'
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [Real.norm_eq_abs,abs_mul ((ell n)^d),abs_of_pos (pow_pos (ell_pos n) d)]

end Rates
end Subthree
