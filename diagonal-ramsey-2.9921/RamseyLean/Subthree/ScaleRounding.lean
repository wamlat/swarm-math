import Subthree.PricePolynomial

/-! One-sided rounding for arbitrary natural quotients. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

lemma rounded_down (a b : ℕ) : ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  by_cases h : b = 0
  · simp [h]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < b)]
  exact_mod_cast Nat.div_mul_le_self a b

lemma rounded_up (a b : ℕ) : (a:ℝ)/b ≤ ((a/b+1:ℕ):ℝ) := by
  by_cases h : b = 0
  · simp [h]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < b),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a (Nat.pos_of_ne_zero h)).le

lemma lower_div (a b : ℕ) : val (a/b) ≤ (a:ℝ)/b/E :=
  div_le_div_of_nonneg_right (rounded_down _ _) base.le

lemma upper_div (a b : ℕ) : (a:ℝ)/b/E ≤ val (a/b+1) :=
  div_le_div_of_nonneg_right (rounded_up _ _) base.le

lemma lower_frac (a b : ℕ) : val (E*a/b) ≤ (a:ℝ)/b := by
  refine (lower_div _ _).trans_eq ?_
  rw [Nat.cast_mul,mul_div_assoc,mul_div_cancel_left₀ _ base.ne']

lemma upper_frac (a b : ℕ) : (a:ℝ)/b ≤ val (E*a/b+1) := by
  apply le_trans _ (upper_div (E*a) b)
  rw [Nat.cast_mul,mul_div_assoc,mul_div_cancel_left₀ _ base.ne']

lemma val_mul (x y : ℕ) : val (x*y) = (x:ℝ) * val y := by
  rw [val,val,Nat.cast_mul,mul_div_assoc]

lemma val_pos {n : ℕ} (hn : 0 < n) : 0 < val n :=
  div_pos (by exact_mod_cast hn) base

lemma val_le {x y : ℕ} : val x ≤ val y ↔ x ≤ y := by
  rw [val,val,div_le_div_iff_of_pos_right base]
  exact Nat.cast_le

lemma val_lt {x y : ℕ} : val x < val y ↔ x < y := by
  rw [val,val,div_lt_div_iff_of_pos_right base]
  exact Nat.cast_lt

lemma val_one_mul (n : ℕ) : val (E*n) = n := by
  rw [mul_comm,val_mul,val_base,mul_one]

end Enclose
end Subthree.Regular
