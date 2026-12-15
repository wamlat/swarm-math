import Subthree.PowerGrowth

/-! Products of a power with slowly growing functions and decay of every strictly negative degree. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ} {a b : ℝ}

lemma Degree.rpow (a : ℝ) : Degree (fun n : ℕ => (n:ℝ)^a) a := by
  intro p hp
  have h := (Slow.constant 1) (p-a) (sub_pos.mpr hp)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.rpow_sub hn',one_div,inv_div]

lemma Degree.sqrt : Degree (fun n : ℕ => √(n:ℝ)) (1/2) := by
  simpa only [Real.sqrt_eq_rpow] using Degree.rpow (1/2)

lemma Degree.div_nat (hf : Degree f a) : Degree (fun n => f n / n) (a-1) := by
  simpa only [sub_eq_add_neg,Real.rpow_neg_one,div_eq_mul_inv] using hf.mul (Degree.rpow (-1))

lemma Degree.zero (hf : Degree f a) (ha : a < 0) : Tendsto f atTop (𝓝 0) := by
  simpa only [Real.rpow_zero,div_one] using hf 0 ha

lemma Degree.rapid (hf : Degree f a) (ha : a < 0) : Rapid f :=
  fun d => (hf.left (slow_ell.pow d)).zero ha

lemma Degree.scale (hf : Degree f a) (c : ℝ) : Degree (fun n => c*f n) a :=
  hf.left (Slow.constant c)

lemma Degree.div (hf : Degree f a) (c : ℝ) : Degree (fun n => f n/c) a := by
  simpa only [div_eq_mul_inv] using hf.right (Slow.constant c⁻¹)


end Rates

end Subthree
