import Subthree.SamplingRare

/-! Exceptional errors absorb exponential factors in the short length, hence also every logarithmic power. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ} {a b : ℝ}

lemma Tiny.abs (hf : Tiny f) : Tiny (fun n => |f n|) := by
  intro A
  have ht := (hf A).abs
  simpa only [abs_zero,abs_mul,abs_of_pos (exp_pos _)] using ht

lemma Tiny.mul (hf : Tiny f) {B : ℝ} (hg : ∀ᶠ n in atTop, |g n| ≤ exp (B * rounds n)) :
    Tiny (fun n => g n*f n) := by
  intro A
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hf.abs (A+B))
    (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards [hg] with n hn
  rw [abs_mul,abs_of_pos (exp_pos _),abs_mul,add_mul,Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (abs_nonneg _)) (exp_pos _).le

lemma Tiny.rapid (hf : Tiny f) : Rapid f := by
  intro d
  have h (n : ℕ) : |ell n ^ d| ≤ exp (d*rounds n) := by
    rw [abs_of_pos (pow_pos (ell_pos n) _),Real.exp_nat_mul]
    apply pow_le_pow_left₀ (ell_pos n).le
    exact (ell_rounds n).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  exact (hf.mul (Eventually.of_forall h)).zero

lemma Tiny.of_bound (h : ∀ A : ℝ, ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ exp (-(A*rounds n))) :
    Tiny f := by
  intro A
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp rounds_limit)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact (h A).mono fun n hn => mul_nonneg (exp_pos _).le hn.1
  filter_upwards [h (A+1)] with n hn
  apply (mul_le_mul_of_nonneg_left hn.2 (exp_pos _).le).trans_eq
  rw [← Real.exp_add,show A*rounds n + -((A+1)*rounds n) = -(rounds n:ℝ) by ring]
  rfl


end Rates

end Subthree
