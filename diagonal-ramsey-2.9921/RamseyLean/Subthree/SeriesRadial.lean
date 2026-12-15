import Subthree.SeriesScale

/-! Saturate at zero for large negative exponents. No lower bound
on the real part is needed. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

def radial (x : ℕ) :=
  if x ≤ 2*D then chop (small quarter ^ 32) (small x ^ 32) else 0

lemma small_pos (x : ℕ) : 0 < small x := by
  have hp : 0 < val (small x) := zero_lt_one.trans_le (small_one _)
  by_contra! h
  simp [val,Nat.eq_zero_of_le_zero h] at hp

lemma lifted_eq (x : ℕ) :
    exp (lifted x) = ((small quarter ^ 32:ℕ):ℝ)/((small x ^ 32:ℕ):ℝ) := by
  have hp := zero_lt_one.trans_le (small_one quarter)
  have hq := zero_lt_one.trans_le (small_one x)
  rw [lifted,show (32:ℝ) = ((32:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_sub,
    Real.exp_log hp,Real.exp_log hq,val,val,Nat.cast_pow,Nat.cast_pow]
  rw [div_div_div_cancel_right₀ D_pos.ne',div_pow]

lemma saturate {x : ℕ} (hx : 2*D < x) : exp (shift x) ≤ 52000000/(D:ℝ) := by
  have hu : 2 ≤ val x := by
    rw [val,le_div_iff₀ D_pos]
    exact_mod_cast hx.le
  have hs : shift x ≤ -56 := by unfold shift; linarith only [hu]
  apply (Real.exp_le_exp.mpr hs).trans
  have he := Real.exp_nat_mul 1 56
  rw [Nat.cast_ofNat,mul_one] at he
  rw [Real.exp_neg,he]
  apply (inv_anti₀ (by positivity : (0:ℝ) < (5/2)^56)
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] : 5/2 ≤ exp 1) 56)).trans
  norm_num [D]

theorem radial_error (x : ℕ) :
    |exp (shift x) - val (radial x)| ≤ 52000001/(D:ℝ) := by
  rw [radial]
  split
  · rename_i hx
    apply (abs_sub_le _ (exp (lifted x)) _).trans
    have hh := chop_error (small quarter ^ 32) (pow_pos (small_pos x) 32)
    rw [← lifted_eq] at hh
    exact (add_le_add (lifted_error hx) hh).trans_eq (by ring)
  rename_i hx
  rw [show val 0 = 0 by simp [val],sub_zero,abs_of_pos (exp_pos _)]
  exact (saturate (not_le.mp hx)).trans (div_le_div_of_nonneg_right (by norm_num) D_pos.le)

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
