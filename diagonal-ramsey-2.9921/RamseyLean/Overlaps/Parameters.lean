module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Exact logarithmic comparisons for the overlap tilt. -/

@[expose] public section

noncomputable section
namespace Overlaps
open Real

/-- The common normalization of the two gains. -/
def psi (x : ℝ) := x - 1 - log x

namespace Param
def t : ℝ := 7 / 25
def h : ℝ := -log t / (1-t)
def a : ℝ := h - 1
def b : ℝ := 1/t - h
def s : ℝ := log (a/(t*b)) / (a+b)
def c : ℝ := (1-t) * exp (s*a) / a

lemma t_pos : 0 < t := by norm_num [t]
lemma t_lt : t < 1 := by norm_num [t]
lemma h_def : (1-t)*h = -log t := by
  unfold h
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr t_lt.ne')]

lemma a_bounds : 7679/10000 < a ∧ a < 769/1000 := by
  have hl := Real.sum_range_le_log_div (x := 3/53) (by norm_num) (by norm_num) 2
  have hu := Real.log_div_le_sum_range_add (x := 3/53) (by norm_num) (by norm_num) 2
  rw [show (1+(3:ℝ)/53)/(1-3/53) = 7/25 * (2*2) by norm_num,
    Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)] at hl hu
  norm_num [Finset.sum_range_succ] at hl hu
  unfold a h t
  rw [show (1:ℝ) - 7/25 = 18/25 by norm_num, div_div_eq_mul_div]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

lemma a_pos : 0 < a := by linarith [a_bounds.1]
lemma h_pos : 0 < h := by have := a_pos; unfold a at this; linarith
lemma ab_sum : a + b = 18/7 := by unfold a b t; ring
lemma a_lt_b : a < b := by linarith [ab_sum, a_bounds.2]
lemma b_pos : 0 < b := a_pos.trans a_lt_b

lemma s_bounds : (1+t)/8 < s ∧ s < 1/4 := by
  have htb : 0 < t*b := mul_pos t_pos b_pos
  have lo : 38/25 < a/(t*b) := by
    rw [lt_div_iff₀ htb]
    unfold t
    linarith [ab_sum, a_bounds.1]
  have hi : a/(t*b) < 31/20 := by
    rw [div_lt_iff₀ htb]
    unfold t
    linarith [ab_sum, a_bounds.2]
  have L := Real.sum_range_le_log_div (x := 13/63) (by norm_num) (by norm_num) 1
  rw [show (1+(13:ℝ)/63)/(1-13/63) = 38/25 by norm_num] at L
  norm_num [Finset.sum_range_succ] at L
  have L' := log_lt_log (by norm_num) lo
  have U := log_le_sub_one_of_pos ((by norm_num : (0:ℝ) < 38/25).trans lo)
  unfold s
  rw [ab_sum]
  constructor
  · rw [show (1+t)/8 = (4:ℝ)/25 by norm_num [t]]
    linarith
  · linarith

lemma s_pos : 0 < s := by linarith [t_pos, s_bounds.1]
lemma c_pos : 0 < c := div_pos (mul_pos (sub_pos.mpr t_lt) (exp_pos _)) a_pos

lemma psi_eq : psi (t*h) = psi h := by
  unfold psi
  rw [Real.log_mul t_pos.ne' h_pos.ne']
  linarith [h_def]

lemma h_b : t*(h+b)=1 := by
  unfold b
  rw [add_sub_cancel, mul_div_cancel₀ _ t_pos.ne']

lemma s_contact : exp (s*(a+b)) = a/(t*b) := by
  have hab : 0 < a+b := add_pos a_pos b_pos
  unfold s
  rw [div_mul_cancel₀ _ hab.ne', Real.exp_log (div_pos a_pos (mul_pos t_pos b_pos))]

end Param
end Overlaps
