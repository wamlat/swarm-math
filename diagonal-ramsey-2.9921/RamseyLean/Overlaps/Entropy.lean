module

public import Overlaps.Bounds
public import Overlaps.Cost

/-! The entropy end of the profile and its two changes of base. -/

@[expose] public section
noncomputable section
namespace Overlaps.Bounds
open Real

def binary (x : ℝ) := -(x * log x + (1-x)*log (1-x))

def firstKnot : ℝ := 10050336854 / 10^12

lemma log100 : log (100:ℝ) < 4.60517023 := by
  have h := Real.log_div_le_sum_range_add (x := 9/41) (by norm_num) (by norm_num) 6
  rw [show (1+(9:ℝ)/41)/(1-9/41) = 100/2^6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [Real.log_two_lt_d9]

lemma log99 : log ((100:ℝ)/99) < 0.01005033586 := by
  have h := Real.log_div_le_sum_range_add (x := 1/199) (by norm_num) (by norm_num) 3
  rw [show (1+(1:ℝ)/199)/(1-1/199) = 100/99 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma cross_term {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * log y - x * log x ≤ y - x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, hy.le]
  have a := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy h)) h.le
  rw [Real.log_div hy.ne' h.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at a
  exact a

lemma binary_tangent {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    binary x ≤ x*log 100 + (1-x)*log (100/99) := by
  have a := cross_term hx (show 0 < (100:ℝ)⁻¹ by norm_num)
  have b := cross_term (sub_nonneg.mpr hx') (show 0 < ((100:ℝ)/99)⁻¹ by norm_num)
  rw [log_inv] at a b
  unfold binary
  linarith only [a,b]

lemma first_segment {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/100) :
    binary x < mix firstKnot (knot 4) (100*x) := by
  have he : knot 4 = (56001535355:ℝ)/10^12 := by rfl
  have h1 : log (100/99) < firstKnot := by unfold firstKnot; linarith only [log99]
  have h2 : (1/100)*log 100 + (99/100)*log (100/99) < knot 4 := by
    rw [he]
    linarith only [log99,log100]
  have h := binary_tangent hx (show x ≤ 1 by linarith)
  unfold mix
  rcases hx.eq_or_lt with h0|h0
  · rw [← h0] at h ⊢
    linarith only [h,h1]
  have h3 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 1-100*x by linarith)
  have h4 := mul_lt_mul_of_pos_left h2 (show 0 < 100*x by positivity)
  linarith only [h,h3,h4]

lemma small_entropy {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/100) :
    binary x < √(x*(1-x)) := by
  have h : binary x ≤ x * (1-log x) := by
    have a := cross_term (show 0 ≤ 1-x by linarith) (show (0:ℝ) < 1 by norm_num)
    rw [log_one] at a
    unfold binary
    linarith only [a]
  have ht := Real.sqrt_pos.mpr hx
  have hs : √x ≤ 1/10 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have hl := Real.log_le_sub_one_of_pos (div_pos (show (0:ℝ) < 1/10 by norm_num) ht)
  rw [Real.log_div (by norm_num) ht.ne', Real.log_sqrt hx.le, one_div, Real.log_inv] at hl
  have ha := mul_le_mul_of_nonneg_left hl ht.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ ht.ne'] at ha
  have hb := log100
  rw [show (100:ℝ) = 10^2 by norm_num, Real.log_pow] at hb
  push_cast at hb
  have hc : √x*(1-log x) < 9/10 := by
    linarith only [hs,ht,ha,mul_lt_mul_of_pos_left hb ht]
  have hd : (9:ℝ)/10 < √(1-x) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have he := mul_lt_mul_of_pos_left (hc.trans hd) ht
  rw [← mul_assoc, Real.mul_self_sqrt hx.le, ← Real.sqrt_mul hx.le] at he
  exact h.trans_lt he

theorem change_base {z : ℝ} (hz : 0 < z) : exp (1.14254*z) < (3.135:ℝ)^z := by
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_lt_exp]
  exact mul_lt_mul_of_pos_right base_diagonal hz

theorem floor_bound {k : ℕ} (hk : 0 < k) :
    exp (1.14254 * √((k:ℝ) * (⌊0.924*(k:ℝ)⌋₊:ℝ))) < (3:ℝ)^k := by
  have h := Nat.floor_le (show 0 ≤ 0.924*(k:ℝ) by positivity)
  have h1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k))
  rw [show (k:ℝ)*(0.924*k) = (k:ℝ)^2*0.924 by ring, Real.sqrt_mul (sq_nonneg (k:ℝ)),
    Real.sqrt_sq (Nat.cast_nonneg _)] at h1
  have hl : 1.14254*√((k:ℝ)*(⌊0.924*(k:ℝ)⌋₊:ℝ)) < k * log 3 := by
    linarith only [h1, mul_lt_mul_of_pos_left base_off_diagonal (show 0 < (k:ℝ) by positivity)]
  have he := Real.exp_lt_exp.mpr hl
  rwa [Real.exp_nat_mul, Real.exp_log (by norm_num)] at he

end Overlaps.Bounds
