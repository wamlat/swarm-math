import Subthree.SeriesRadial

/-! Combine the radial factor and the unit complex phase before
rounding the real and imaginary coordinates. -/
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

def arg (x y : ℕ) := (shift x:ℂ) + (val y:ℂ)*Complex.I
def polar (x y : ℕ) := (val (radial x):ℂ)*four y Complex.I

lemma radial_le (x : ℕ) : val (radial x) ≤ 19684 := by
  have he := exp_cap ((shift_cap x).trans (by norm_num))
  have h := (abs_le.mp (radial_error x)).1
  have ht : (52000001:ℝ)/D ≤ 1 := by norm_num [D]
  linarith only [he,h,ht]

variable {y : ℕ}

theorem approx_error (x : ℕ) (hy : y ≤ 2*D) :
    ‖Complex.exp (arg x y) - polar x y‖ ≤ 53000000/(D:ℝ) := by
  rw [arg,Complex.exp_add,← Complex.ofReal_exp,polar]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    ((val (radial x):ℂ)*Complex.exp ((val y:ℂ)*Complex.I)) _).trans
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Complex.norm_of_nonneg (val_pos _)]
  apply (add_le_add (radial_error x) (mul_le_mul (radial_le x)
    (tail hy Complex.I_pow_four Complex.norm_I) (norm_nonneg _) (by norm_num))).trans
  norm_num [D]

lemma norm_approx (x : ℕ) (hy : y ≤ 2*D) : ‖polar x y‖ ≤ 20000 := by
  apply (norm_le_norm_sub_add (polar x y) (Complex.exp (arg x y))).trans
  rw [norm_sub_rev,Complex.norm_exp,show (arg x y).re = shift x by simp [arg]]
  apply (add_le_add (approx_error x hy) (exp_cap ((shift_cap x).trans (by norm_num)))).trans
  norm_num [D]

lemma four_I (y : ℕ) :
    four y Complex.I = ((value y 0-value y 2:ℝ):ℂ) +
      ((value y 1-value y 3:ℝ):ℂ)*Complex.I := by
  rw [four,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul],Complex.I_sq]
  push_cast
  ring

lemma real_part (x y : ℕ) :
    (polar x y).re = val (radial x)*(value y 0-value y 2) := by simp [polar,four_I]

lemma imag_part (x y : ℕ) :
    (polar x y).im = val (radial x)*(value y 1-value y 3) := by simp [polar,four_I]

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
