import Subthree.CountBlocks

/-! Integer moments growing at most linearly after taking roots give
an exponential tail, uniformly over all finite laws and all real cutoffs. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Weighted Finset

namespace Labels
variable {W V I : Type} [Fintype W] [Fintype V] [DecidableEq I]
  {μ : Weights W} {ν : Weights V} {n k : ℕ} {C : ℝ}
  {f : W → Finset I} {g : V → Finset I}

omit [DecidableEq I] in
lemma markov {z : W → ℝ} (hz : ∀ i, 0 ≤ z i) (μ : Weights W)
    {t : ℝ} (ht : 0 ≤ t) (p : ℕ) :
    above μ z t * t^p ≤ μ.mean (fun i => (z i)^p) := by
  rw [above,← Weights.mean_right]
  apply μ.mean_mono
  intro i
  split
  · rename_i h
    rw [one_mul]
    exact pow_le_pow_left₀ ht h.le p
  rw [zero_mul]
  exact pow_nonneg (hz i) _

omit [DecidableEq I] in
lemma tail_power {z : W → ℝ} {B : ℝ} (hz : ∀ i, 0 ≤ z i) (hB : 1 ≤ B)
    (hC : 0 < C) (h : ∀ p : ℕ, 0 < p → μ.mean (fun i => (z i)^p) ≤ B * (C*p)^p)
    (t : ℝ) (ht : 0 ≤ t) : above μ z t ≤ 2*B * exp (-(log 2/(2*C)*t)) := by
  let p := ⌊t/(2*C)⌋₊
  have hp : (p:ℝ) ≤ t/(2*C) := Nat.floor_le (by positivity)
  have hp' : t/(2*C) < (p:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hm : above μ z t * 2^p ≤ B := by
    rcases Nat.eq_zero_or_pos p with h0|h0
    · rw [h0,pow_zero,mul_one]
      exact le_trans (μ.mean_le (by intro i; split <;> norm_num)) hB
    have hq : (0:ℝ) < p := by exact_mod_cast h0
    have hle : 2*(C*p) ≤ t := by
      have he := (le_div_iff₀ (by positivity : 0 < 2*C)).mp hp
      linarith only [he]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (C*p)^p)
    rw [mul_assoc,← mul_pow]
    have hn : 0 ≤ above μ z t := μ.mean_nonneg (by intro i; split <;> norm_num)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle p) hn).trans
      ((markov hz μ ht p).trans (h p h0))
  apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^p)).mpr hm |>.trans
  have he : (2:ℝ)^p = exp (p*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
  rw [he,div_eq_mul_inv,← exp_neg,show 2*B = B*exp (log 2) by rw [exp_log (by norm_num),mul_comm],
    mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hb.le
  rw [exp_le_exp,div_mul_eq_mul_div]
  have hs := mul_le_mul_of_nonneg_left hp'.le hl.le
  rw [mul_div_assoc]
  linarith only [hs]

def speed (C : ℝ) := log 2 / (2*C) / 2

omit [DecidableEq I] in
theorem exp_power {z : W → ℝ} {B : ℝ} (hz : ∀ i, 0 ≤ z i) (hB : 1 ≤ B)
    (hC : 0 < C) (h : ∀ p : ℕ, 0 < p → μ.mean (fun i => (z i)^p) ≤ B * (C*p)^p) :
    μ.mean (fun i => exp (speed C*z i)) ≤ 1+4*B := by
  rw [show (4:ℝ)*B = 2*(2*B) by ring]
  have hl : 0 < log 2 := log_pos (by norm_num)
  exact from_tail (by positivity) (tail_power hz hB hC h)

theorem Short.exponential (h : Short μ f n C) (hC : 0 < C)
    (hk : 0 < k) {S : Finset I} (hs : S.card ≤ k*n) :
    μ.mean (fun i => exp (speed (k*C)*count S (f i))) ≤ 1+4*(k:ℝ) := by
  apply exp_power (fun i => count_nn _ _) (by exact_mod_cast hk) (by positivity)
  intro p hp
  apply (h.long hk hs hp).trans
  exact le_of_eq (by rw [mul_assoc (k:ℝ) C, mul_pow (k:ℝ)]; ring)

end Labels
end Subthree
