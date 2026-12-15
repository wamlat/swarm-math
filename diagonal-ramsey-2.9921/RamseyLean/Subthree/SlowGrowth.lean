import Subthree.ResidualError

/-! Scalar rate estimates for the information argument. A slow function
is little o of every positive power. A rapid one tends to zero even
after multiplication by an arbitrary fixed power of the logarithm. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ}

def ell (n : ℕ) := 1 + log n
def root (n : ℕ) := √(ell n)
def penalty (n : ℕ) := exp (-(root n))

def Slow (f : ℕ → ℝ) := ∀ r : ℝ, 0 < r →
  Tendsto (fun n : ℕ => f n / (n:ℝ)^r) atTop (𝓝 0)

def Rapid (f : ℕ → ℝ) := ∀ d : ℕ,
  Tendsto (fun n : ℕ => (ell n)^d * f n) atTop (𝓝 0)

lemma ell_one (n : ℕ) : 1 ≤ ell n := by
  rcases Nat.eq_zero_or_pos n with he|he
  · simp [ell,he]
  exact le_add_of_nonneg_right (log_nonneg (by exact_mod_cast he))

lemma ell_pos (n : ℕ) : 0 < ell n := zero_lt_one.trans_le (ell_one n)

lemma root_sq (n : ℕ) : root n ^ 2 = ell n := Real.sq_sqrt (ell_pos n).le

lemma root_limit : Tendsto root atTop atTop := by
  apply Real.tendsto_sqrt_atTop.comp
  exact tendsto_atTop_mono (f := fun n : ℕ => log n)
    (fun n => le_add_of_nonneg_left zero_le_one) (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))

lemma penalty_pos (n : ℕ) : 0 < penalty n := exp_pos _

lemma Slow.constant (c : ℝ) : Slow (fun _ => c) := by
  intro r hr
  exact ((tendsto_rpow_atTop hr).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop c

lemma Slow.add (hf : Slow f) (hg : Slow g) : Slow (fun n => f n + g n) := by
  intro r hr
  simpa only [add_div,add_zero] using (hf r hr).add (hg r hr)

lemma Slow.mul (hf : Slow f) (hg : Slow g) : Slow (fun n => f n * g n) := by
  intro r hr
  have hp : 0 < r/2 := by positivity
  have hl := (hf _ hp).mul (hg _ hp)
  rw [zero_mul] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_mul_div_comm,← Real.rpow_add hn',add_halves]

lemma Slow.pow (hf : Slow f) (p : ℕ) : Slow (fun n => f n ^ p) := by
  induction p with
  | zero => simpa only [pow_zero] using Slow.constant 1
  | succ p ih => simpa only [pow_succ] using ih.mul hf

lemma Slow.smaller (hg : Slow g) (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ g n) : Slow f := by
  intro r hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg r hr)
  · filter_upwards [h] with n hn using div_nonneg hn.1 (by positivity)
  filter_upwards [h] with n hn using div_le_div_of_nonneg_right hn.2 (by positivity)

lemma Slow.congr (hf : Slow f) (he : f =ᶠ[atTop] g) : Slow g := by
  intro r hr
  apply (hf r hr).congr'
  filter_upwards [he] with n hn using congrArg (fun x => x/(n:ℝ)^r) hn

lemma slow_exp_root : Slow (fun n => exp (root n)) := by
  intro r hr
  have hz : Tendsto (fun n => exp (-(root n)) * exp r) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul,pow_zero,one_mul] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp root_limit).mul_const (exp r)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [root_limit.eventually (eventually_ge_atTop (2/r)),
    eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  rw [Real.rpow_def_of_pos hp,← exp_sub,← exp_add,exp_le_exp]
  have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp hn) (show 0 ≤ root n from
    Real.sqrt_nonneg _)
  have he := root_sq n
  unfold ell at he
  linarith only [hm,congrArg (fun x => x*r) he]

lemma slow_root : Slow root := slow_exp_root.smaller (Eventually.of_forall fun n =>
  ⟨Real.sqrt_nonneg _,by linarith only [Real.add_one_le_exp (root n)]⟩)

lemma slow_ell : Slow ell :=
  (slow_root.pow 2).congr (Eventually.of_forall root_sq)

lemma rapid_penalty : Rapid penalty := by
  intro d
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2*d)).comp root_limit
  simpa only [Function.comp_def,pow_mul,root_sq,penalty] using h

end Rates
end Subthree
