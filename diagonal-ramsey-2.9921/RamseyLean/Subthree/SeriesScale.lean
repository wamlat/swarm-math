import Subthree.SeriesRounding

/-! Recover a real exponential from two positive small-argument
approximations. Taking logarithms first bounds the accumulated
error in their ratio to the power 32. -/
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

def quarter : ℕ := D / 4
def shift (x : ℕ) := 8-32*val x
def lifted (x : ℕ) := 32*(Real.log (val (small quarter)) - Real.log (val (small x)))

variable {x : ℕ} {a b : ℝ}

lemma real_log_lip (ha : 1 ≤ a) (hb : 1 ≤ b) : |Real.log a - Real.log b| ≤ |a-b| := by
  have he := log_lip (z := (b:ℂ)) (w := (a:ℂ)) zero_lt_one hb ha
  rw [← Complex.ofReal_log (zero_le_one.trans ha),← Complex.ofReal_log (zero_le_one.trans hb),
    ← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,inv_one,one_mul] at he
  exact he

lemma real_exp_lip {m : ℝ} (ha : exp a ≤ m) (hb : exp b ≤ m) :
    |exp a-exp b| ≤ m*|a-b| := by
  have he := exp_lip (z := (b:ℂ)) (w := (a:ℂ)) hb ha
  rw [← Complex.ofReal_exp,← Complex.ofReal_exp,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at he
  exact he

lemma exp_cap (ha : a ≤ 9) : exp a ≤ 19683 := by
  have he := Real.exp_nat_mul 1 9
  rw [Nat.cast_ofNat,mul_one] at he
  apply (Real.exp_le_exp.mpr ha).trans
  rw [he]
  exact (pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_three.le 9).trans_eq (by norm_num)

lemma log_small (hx : x ≤ 2*D) : |val x - Real.log (val (small x))| ≤ 41/(D:ℝ) := by
  have h := (real_log_lip (Real.one_le_exp (val_pos x)) (small_one x)).trans (small_error hx)
  rwa [Real.log_exp] at h

lemma val_quarter : val quarter = 1/4 := by norm_num [val,quarter,D]

lemma lift_error (hx : x ≤ 2*D) : |shift x - lifted x| ≤ 2624/(D:ℝ) := by
  have ha := log_small (show quarter ≤ 2*D by decide)
  rw [val_quarter] at ha
  obtain ⟨hh,hi⟩ := abs_le.mp ha
  obtain ⟨hl,hr⟩ := abs_le.mp (log_small hx)
  unfold shift lifted
  rw [abs_le]
  simp only [D,Nat.cast_pow,Nat.cast_ofNat] at hh hi hl hr ⊢
  constructor <;> linarith only [hh,hi,hl,hr]

lemma shift_cap (x : ℕ) : shift x ≤ 8 := sub_le_self _ (mul_nonneg (by norm_num) (val_pos _))

lemma lifted_error (hx : x ≤ 2*D) :
    |exp (shift x) - exp (lifted x)| ≤ 52000000/(D:ℝ) := by
  have hh := lift_error hx
  have ht : 2624/(D:ℝ) ≤ 1 := by norm_num [D]
  have hu := shift_cap x
  have hv : lifted x ≤ 9 := by linarith only [(abs_le.mp hh).1,ht,hu]
  apply (real_exp_lip (exp_cap (hu.trans (by norm_num))) (exp_cap hv)).trans
  apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 19683)).trans
  norm_num [D]

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
