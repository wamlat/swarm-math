import Subthree.ShiftSigns
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Control the divided differences by the same exponent as the
translated objective. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Turns

namespace Curve

variable (p : Curve)
def slope0 (w : ℝ) := (p.g w - p.g 0)/w
def remainder (w : ℝ) := p.slope0 w - p.d 0
def piece (x t : ℝ) := exp (-t) * p.remainder (x*t) / x

lemma kernel_eq {w : ℝ} (hw : 0 < w) : p.kernel w = p.d w + p.d 0 - 2*p.slope0 w := by
  unfold kernel lower slope0
  field_simp

structure Growth (l B : ℝ) : Prop where
  lo : 0 ≤ l
  hi : l < 1
  nn : 0 ≤ B
  bound : ∀ w, |p.d w| ≤ B * exp (l*w)

namespace Growth
variable {p : Curve} {l B : ℝ} (h : p.Growth l B)
include h

lemma cap {w y : ℝ} (hy : y ≤ w) : |p.d y| ≤ B*exp (l*w) :=
  (h.bound y).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy h.lo)) h.nn)

lemma slope {w : ℝ} (hw : 0 < w) : |p.slope0 w| ≤ B*exp (l*w) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope p.g p.d hw p.cg.continuousOn
    (fun z _ => p.first z)
  rw [sub_zero] at he
  rw [slope0,← he]
  exact h.cap ht.2.le

lemma remainder_bound {w : ℝ} (hw : 0 < w) :
    |p.remainder w| ≤ 2*B*exp (l*w) := by
  apply (abs_sub _ _).trans
  linarith only [h.slope hw,h.cap hw.le]

lemma kernel_bound {w : ℝ} (hw : 0 < w) : |p.kernel w| ≤ 4*B*exp (l*w) := by
  rw [p.kernel_eq hw]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  linarith only [h.bound w,h.cap hw.le,h.slope hw]

lemma sample_bound {w : ℝ} (hw : 0 < w) (x : ℝ) :
    ‖sample p.kernel x w‖ ≤ 4*B*exp ((x+l)*w) := by
  rw [sample,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_right (h.kernel_bound hw) (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← exp_add,add_mul,mul_comm l,add_comm (w*l),mul_comm w]

lemma good (hp : p.Behavior) : Good p.kernel (-l) := by
  refine ⟨p.kernel_meas,p.kernel_ne hp.nonzero,p.kernel_order hp.order,?_,?_⟩
  · intro x hx
    have hi : Integrable (fun w => exp ((x+l)*w)) ray :=
      integrableOn_exp_mul_Ioi (by linarith only [hx]) 0
    have hm := p.kernel_meas
    exact (hi.const_mul (4*B)).mono' (by unfold sample; fun_prop)
      (on_ray.mono fun _ hw => h.sample_bound hw x)
  intro x hx
  have hi : Integrable (fun w => w * exp ((x+l)*w)) ray := by
    simpa [ray,IntegrableOn] using (integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 1) (p := 1) (b := -(x+l)) (by norm_num) (by norm_num) (by linarith only [hx]))
  have hm := p.kernel_meas
  apply (hi.const_mul (4*B)).mono' (by unfold sample adjust; fun_prop)
  filter_upwards [on_ray] with w hw
  rw [sample,adjust,sub_zero,mul_assoc,norm_mul,Real.norm_of_nonneg hw.le]
  exact (mul_le_mul_of_nonneg_left (h.sample_bound hw x) hw.le).trans_eq (mul_left_comm _ _ _)

end Growth
end Curve

end Turns

end Subthree.Marginal.Extreme
