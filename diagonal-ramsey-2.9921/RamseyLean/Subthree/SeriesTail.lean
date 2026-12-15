import Subthree.SeriesGroups

/-! On the disc of radius two, the common truncation error is
at most forty units of the fixed-point denominator. -/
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

variable {x : ℕ} {u : ℂ}

lemma tail (hx : x ≤ 2*D) (hu : u^4 = 1) (hv : ‖u‖ = 1) :
    ‖Complex.exp ((val x:ℂ)*u) - four x u‖ ≤ 40/(D:ℝ) := by
  have hm : ‖(val x:ℂ)*u‖ ≤ 2 := by
    rw [norm_mul,Complex.norm_of_nonneg (val_pos x),hv,mul_one]
    exact val_bound hx
  rw [← taylor x hu]
  apply (Complex.exp_bound' (n := 32) (x := (val x:ℂ)*u)
    (by rw [show ((32:ℕ).succ:ℝ) = 33 by norm_num]; linarith only [hm])).trans
  have ht : 0 ≤ ((32:ℕ).factorial:ℝ) := Nat.cast_nonneg _
  apply (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm 32) ht)
    (by norm_num : (0:ℝ) ≤ 2)).trans
  norm_num [D,Nat.factorial]

def num (x : ℕ) := part x 0 + part x 1 + part x 2 + part x 3

lemma real_eq (x : ℕ) :
    four x 1 = (((num x:ℝ)/den:ℝ):ℂ) := by
  simp only [four,value,num,one_pow,mul_one]
  push_cast
  rw [add_div,add_div,add_div]

lemma real_bound (hx : x ≤ 2*D) :
    |exp (val x) - (num x:ℝ)/den| ≤ 40/(D:ℝ) := by
  have he := tail hx (u := 1) (by norm_num) (norm_one)
  rw [real_eq,mul_one,← Complex.ofReal_exp,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at he
  exact he

lemma num_lower (x : ℕ) : den ≤ num x := by
  have h : den ≤ part x 0 := by
    rw [part_sum]
    apply le_trans _ (Finset.single_le_sum (f := fun i => c (4*i+0)*x^(4*i+0))
      (fun _ _ => Nat.zero_le _) (show 0 ∈ Finset.range 8 by decide))
    simp [c,den]
  exact h.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
