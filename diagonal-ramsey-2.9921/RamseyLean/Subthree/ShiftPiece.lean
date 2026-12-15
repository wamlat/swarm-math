import Subthree.ShiftGrowth

/-! Differentiate the averaged second-order remainder and change
variables in its derivative. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Turns

namespace Curve
variable (p : Curve)

def derivative (x t : ℝ) := exp (-t) * p.kernel (x*t) / x^2

lemma piece_deriv {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (fun v => p.piece v t) (p.derivative x t) x := by
  have h := (hasDerivAt_id' x).mul_const t
  have h₁ := ((p.first (x*t)).comp x h).sub_const (p.g 0)
  have h₂ := (h₁.div h (mul_pos hx ht).ne').sub_const (p.d 0)
  convert ((h₂.const_mul (exp (-t))).div (hasDerivAt_id' x) hx.ne') using 1
  · rfl
  · unfold derivative kernel lower
    simp only [Function.comp_apply,Pi.div_apply]
    field_simp
    ring

lemma derivative_meas (x : ℝ) : AEStronglyMeasurable (p.derivative x) ray := by
  have := p.kernel_meas
  unfold derivative
  fun_prop

lemma piece_meas (x : ℝ) : AEStronglyMeasurable (p.piece x) ray := by
  have := p.cg
  apply Measurable.aestronglyMeasurable
  unfold piece remainder slope0
  fun_prop

lemma integrate_derivative {x : ℝ} (hx : 0 < x) :
    (∫ t, p.derivative x t ∂ray) = p.result x := by
  have he (t : ℝ) : p.derivative x t = sample p.kernel (rate x) (x*t) / x^2 := by
    rw [derivative,sample,rate,neg_mul,inv_mul_cancel_left₀ hx.ne',mul_comm]
  simp_rw [he]
  unfold result L ray
  rw [integral_div,integral_comp_mul_left_Ioi _ _ hx,mul_zero,smul_eq_mul]
  ring

namespace Growth
variable {p : Curve} {l B : ℝ} (h : p.Growth l B)
include h

lemma decay {x t : ℝ} (hx : x ≤ 1) (ht : 0 < t) :
    exp (-t) * exp (l*(x*t)) ≤ exp ((l-1)*t) := by
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht.le hx) h.lo]

lemma piece_int {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) : Integrable (p.piece x) ray := by
  have hb : Integrable (fun t => exp ((l-1)*t)) ray :=
    integrableOn_exp_mul_Ioi (sub_neg.mpr h.hi) 0
  apply ((hb.const_mul (2*B)).div_const x).mono' (p.piece_meas x)
  filter_upwards [on_ray] with t ht
  rw [piece,Real.norm_eq_abs,abs_div,abs_of_pos hx,abs_mul,abs_of_pos (exp_pos _)]
  apply div_le_div_of_nonneg_right _ hx.le
  apply le_trans (mul_le_mul_of_nonneg_left (h.remainder_bound (mul_pos hx ht)) (exp_pos _).le)
  rw [mul_left_comm (exp (-t))]
  exact mul_le_mul_of_nonneg_left (h.decay hu ht) (mul_nonneg (by norm_num) h.nn)

lemma derivative_bound {x y t : ℝ} (hx : 0 < x) (hy : x/2 < y) (hu : y ≤ 1) (ht : 0 < t) :
    ‖p.derivative y t‖ ≤ 4*B * exp ((l-1)*t) / (x/2)^2 := by
  have hp := (half_pos hx).trans hy
  rw [derivative,Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg y),
    abs_mul,abs_of_pos (exp_pos _)]
  apply div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.nn) (exp_pos _).le) _
    (sq_pos_of_pos (half_pos hx)) (pow_le_pow_left₀ (half_pos hx).le hy.le 2)
  apply le_trans (mul_le_mul_of_nonneg_left (h.kernel_bound (mul_pos hp ht)) (exp_pos _).le)
  rw [mul_left_comm (exp (-t))]
  exact mul_le_mul_of_nonneg_left (h.decay hu ht) (mul_nonneg (by norm_num) h.nn)

end Growth
end Curve

end Turns

end Subthree.Marginal.Extreme
