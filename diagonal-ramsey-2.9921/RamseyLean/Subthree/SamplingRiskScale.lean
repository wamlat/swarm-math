import Subthree.SamplingUnion

/-! The simultaneous mean-square error is bounded by the thirtieth power of epsilon. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ} {a b : ℝ}

lemma Tiny.mul_nat (hf : Tiny f) : Tiny (fun n => (n:ℝ)*f n) := by
  apply hf.mul (B := 1)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [abs_of_nonneg (Nat.cast_nonneg _),one_mul]
  exact (Real.log_le_iff_le_exp (by positivity : 0 < (n:ℝ))).mp
    ((le_add_of_nonneg_left zero_le_one).trans (ell_rounds n))

lemma Tiny.power (hf : Tiny f) {m : ℕ} (hm : m ≤ 100) :
    ∀ᶠ n in atTop, f n ≤ eps n ^ m := by
  filter_upwards [hf.mul_nat.zero.eventually (ge_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℕ)] with n h hn
  apply le_trans _ (pow_le_pow_of_le_one (eps_pos hn).le (eps_le hn) hm)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  rw [eps_n hn]
  exact h

lemma risk_scale {B c : ℝ} (hb : 0 < B) (hc : 0 < c) :
    ∀ᶠ n in atTop, (rounds n:ℝ) *
      (blockError B n + 4/eps n^4 * (eps n^22/c)^2) ≤ eps n ^ 30 := by
  have h := eps_rapid (rounds_slow.mul (Slow.constant (1+4/c^2))) (by decide : 0 < 10)
  filter_upwards [(block_tiny hb).power (by decide : 40 ≤ 100),
    h.zero.eventually (ge_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℕ)] with n hl hv hn
  have he := eps_pos hn
  apply (mul_le_mul_of_nonneg_left (add_le_add_left hl _) (Nat.cast_nonneg _)).trans
  apply le_trans _ ((mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ eps n ^ 30)).trans_eq
    (one_mul _))
  exact le_of_eq (by field_simp)


end Rates

end Subthree
