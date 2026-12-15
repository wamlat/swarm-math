import Subthree.SeriesTurn

/-! Reduce a nonnegative phase by an integer approximation to
pi over two. The residual error grows linearly in the quotient. -/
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

def period : ℕ := 1570796326794896619230000000
def angle (x r n : ℕ) := arg x r + (n:ℂ)*((π:ℂ)/2*Complex.I)

lemma period_bound : |val period - π/2| ≤ 5000000/(D:ℝ) := by
  norm_num [val,period,D,abs_le]
  constructor <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

lemma rem_bound (y : ℕ) : y%period ≤ 2*D :=
  (Nat.mod_lt y (show 0 < period by decide)).le.trans (by decide)

lemma val_mod (y : ℕ) : val y = val (y%period) + ((y/period:ℕ):ℝ)*val period := by
  have he := congrArg (fun k : ℕ => (k:ℝ)) (Nat.mod_add_div y period)
  simp only [Nat.cast_add,Nat.cast_mul] at he
  unfold val
  rw [← mul_div_assoc,← add_div,mul_comm ((y/period:ℕ):ℝ),he]

lemma angle_norm (x y : ℕ) :
    ‖arg x y - angle x (y%period) (y/period)‖ ≤ ((y/period:ℕ):ℝ)*(5000000/(D:ℝ)) := by
  have he : arg x y - angle x (y%period) (y/period) =
      (((((y/period:ℕ):ℝ)*(val period - π/2)):ℝ):ℂ)*Complex.I := by
    rw [angle,arg,arg,val_mod y]
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left period_bound (Nat.cast_nonneg _)

lemma arg_cap (x y : ℕ) : exp (arg x y).re ≤ 19683 := by
  rw [show (arg x y).re = shift x by simp [arg]]
  exact exp_cap ((shift_cap x).trans (by norm_num))

lemma angle_cap (x r n : ℕ) : exp (angle x r n).re ≤ 19683 := by
  rw [show (angle x r n).re = (arg x r).re by simp [angle]]
  exact arg_cap x r

lemma angle_exp (x r n : ℕ) :
    Complex.exp (angle x r n) = Complex.exp (arg x r)*Complex.I^n := by
  rw [angle,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_pi_div_two_mul_I]

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
