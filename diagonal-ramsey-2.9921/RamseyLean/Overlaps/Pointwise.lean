module

public import Overlaps.Parameters
public import Overlaps.Envelope

/-! Common lower bound for the two exponential gains. -/

@[expose] public section

noncomputable section
namespace Overlaps
open Real

namespace Param
open Envelope

def d : ℝ := (1-t)/2
def g : ℝ := 1-d-s
/-- Reciprocal of K in the manuscript. -/
def p : ℝ := 2*d*a / exp (s*a)

lemma d_pos : 0 < d := half_pos (sub_pos.mpr t_lt)
lemma g_pos : 0 < g := by unfold g d; linarith [s_bounds.2, t_pos]
lemma g_lt : g < 3*s := by unfold g d; linarith [s_bounds.1]
lemma p_pos : 0 < p := div_pos (mul_pos (mul_pos two_pos d_pos) a_pos) (exp_pos _)
lemma pc : p*c = 4*d^2 := by
  have ha := a_pos
  unfold c p d
  field_simp
  ring

lemma p_left : p * exp (s*a) = 2*d*a := div_mul_cancel₀ _ (exp_pos _).ne'

lemma p_right : p * exp (-(s*b)) = 2*d*(t*b) := by
  have hu : exp (s*a) * exp (s*b) = a/(t*b) := by
    rw [← exp_add, ← mul_add, s_contact]
  have ha := a_pos
  have ht := t_pos
  have hb := b_pos
  rw [exp_neg, ← div_eq_mul_inv, p, div_div, hu]
  field_simp

lemma Z_left : Z p a g (log (d*a)) = -a := by
  apply (Z_eq_iff p a g p_pos g_pos _ _).mpr
  rw [exp_log (mul_pos d_pos a_pos), show a+g*(-a)-d*a = s*a by unfold g; ring, p_left]
  ring

lemma Z_right : Z p a g (log (d*b)) = b := by
  have hj : a+t*b = -log t := by
    unfold a
    linarith [h_def, h_b]
  have hv : a+g*b-d*b = -(s*b) - log t := by
    unfold g d
    linarith
  apply (Z_eq_iff p a g p_pos g_pos _ _).mpr
  rw [exp_log (mul_pos d_pos b_pos), hv, exp_sub, exp_log t_pos, ← mul_div_assoc, p_right]
  have ht := t_pos
  field_simp

lemma left_contact :
    W p a g d s h (log (d*a)) = 0 ∧ W₁ p a g d s h (log (d*a)) = 0 := by
  have hj : h + -a = 1 := by unfold a; ring
  unfold W W₁
  rw [Z_left, exp_log (mul_pos d_pos a_pos), hj, mul_neg, neg_neg, p_left]
  unfold g
  constructor <;> ring

lemma right_contact :
    W p a g d s h (log (d*b)) = 0 ∧ W₁ p a g d s h (log (d*b)) = 0 := by
  have hi : 2*d*(t*b)*(h+b) = 2*d*b := by
    rw [show 2*d*(t*b)*(h+b) = 2*d*b*(t*(h+b)) by ring, h_b, mul_one]
  have hj : 2*d*(t*b)*(1-s*(h+b)) = 2*d*(t*b)-s*(2*d*b) := by
    rw [← hi]
    ring
  unfold W W₁
  rw [Z_right, exp_log (mul_pos d_pos b_pos), p_right, hi, hj]
  constructor
  · ring
  · unfold g d
    ring

lemma scalar (x y : ℝ) :
    h + x + y + c*x*y*exp (s*(x+y)) ≤ exp (a+x+t*y) := by
  have hlt := Real.log_lt_log (mul_pos d_pos a_pos) (mul_lt_mul_of_pos_left a_lt_b d_pos)
  have H := lower_bound p a g d s h p_pos g_pos s_pos g_lt hlt
    left_contact.1 right_contact.1 left_contact.2 right_contact.2 (x+y) (d*(y-x))
  have key : a+g*(x+y)-d*(y-x) = (a+x+t*y) - s*(x+y) := by
    unfold g d
    ring
  rw [key, exp_sub, exp_neg] at H
  have hp := p_pos
  have he := exp_pos (s*(x+y))
  apply le_of_mul_le_mul_left _ hp
  have e : p * (h + x + y + c*x*y*exp (s*(x+y))) =
      p*(h+x+y) + (4*d^2)*x*y*exp (s*(x+y)) := by
    rw [← pc]
    ring
  rw [e]
  replace H := mul_le_mul_of_nonneg_right H he.le
  rw [add_mul, add_mul (p * _), mul_assoc p (_ / _) _, div_mul_cancel₀ _ he.ne'] at H
  rw [mul_right_comm (p * _) _ (exp _), mul_assoc p (_⁻¹) _, inv_mul_cancel₀ he.ne'] at H
  linarith only [H]

end Param

lemma exp_normalize (h z : ℝ) (hh : 0 < h) :
    exp (psi h + z) = exp (h-1+z)/h := by
  rw [psi, sub_add_eq_add_sub, Real.exp_sub, exp_log hh]

open Param

/-- Equation (1) with exactly t = 7/25 and h, c, s as in the manuscript. -/
theorem two_overlap_pointwise (x y : ℝ) :
    1 + (x+y+c*x*y*exp (s*(x+y)))/h ≤
      min (exp (psi h+x+t*y)) (exp (psi (t*h)+t*x+y)) := by
  rw [psi_eq, add_assoc (psi h) x, add_assoc (psi h) (t*x),
    exp_normalize _ _ h_pos, exp_normalize _ _ h_pos]
  have l := scalar x y
  have r := scalar y x
  rw [add_comm y x] at r
  unfold a at l r
  apply le_min
  · rw [add_assoc (h-1) x] at l
    rw [le_div_iff₀ h_pos, add_mul, div_mul_cancel₀ _ h_pos.ne']
    linarith only [l]
  · rw [show h-1+y+t*x = h-1+(t*x+y) by ring] at r
    rw [le_div_iff₀ h_pos, add_mul, div_mul_cancel₀ _ h_pos.ne']
    linarith only [r]

/-- The one-overlap alternative holds at any positive tilt. -/
theorem one_overlap_pointwise {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x : ℝ) :
    1 + x/u ≤ min (exp (psi u + x)) (exp (psi (v*u) + v*x)) := by
  rw [exp_normalize _ _ hu, exp_normalize _ _ (mul_pos hv hu)]
  apply le_min
  · field_simp
    linarith [Real.add_one_le_exp (u-1+x)]
  · rw [le_div_iff₀ (mul_pos hv hu), add_mul, mul_left_comm (x/u) v u, div_mul_cancel₀ _ hu.ne']
    linarith [Real.add_one_le_exp (v*u-1+v*x)]

end Overlaps
