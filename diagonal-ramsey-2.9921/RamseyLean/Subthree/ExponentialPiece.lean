import Subthree.ShiftAverage
import Subthree.FourierInsert

/-! Exponential divided differences averaged over the unit interval. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

open Turns


def unit := volume.restrict (Set.Ioc (0:ℝ) 1)
def diff (z : ℂ) (w : ℝ) := (Complex.exp (z*w) - 1)/(w:ℂ) - z
def step (z : ℂ) (w v : ℝ) := z * (Complex.exp (z*w*v) - 1)
def blend (z : ℂ) (c t v : ℝ) := (exp (-t):ℂ)*step z (c*t) v

variable {z : ℂ} {w v c t : ℝ}

lemma unit_mem : ∀ᵐ t ∂unit, t ∈ Icc (0:ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ⟨ht.1.le,ht.2⟩

lemma step_average (z : ℂ) (hw : 0 < w) :
    (∫ v, step z w v ∂unit) = diff z w := by
  unfold unit step
  rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((show Continuous (fun v : ℝ => Complex.exp (z*w*v)) by fun_prop).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const]
  by_cases hz : z = 0
  · simp [diff,hz]
  have h := Complex.ofReal_ne_zero.mpr hw.ne'
  rw [integral_exp_mul_complex (mul_ne_zero hz h),diff]
  simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero,
    sub_zero,one_smul]
  field_simp

lemma step_norm (hz : 0 ≤ z.re) (hw : 0 < w) (hv : v ∈ Icc (0:ℝ) 1) :
    ‖step z w v‖ ≤ 2*‖z‖*exp (z.re*w) := by
  have hb : ‖Complex.exp (z*w*v)‖ ≤ exp (z.re*w) := by
    rw [Complex.norm_exp,exp_le_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_le_of_le_one_right (mul_nonneg hz hw.le) hv.2
  have he := Real.one_le_exp (mul_nonneg hz hw.le)
  rw [step,norm_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
  rw [norm_one,show 2*‖z‖*exp (z.re*w) = ‖z‖*(exp (z.re*w)+exp (z.re*w)) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add hb he) (norm_nonneg _)

lemma diff_norm (hz : 0 ≤ z.re) (hw : 0 < w) :
    ‖diff z w‖ ≤ 2*‖z‖*exp (z.re*w) := by
  rw [← step_average z hw,unit,← intervalIntegral.integral_of_le zero_le_one]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (f := step z w) (a := 0) (b := 1)
    (C := 2*‖z‖*exp (z.re*w)) (fun v hv => step_norm hz hw
      (by rw [uIoc_of_le zero_le_one] at hv; exact ⟨hv.1.le,hv.2⟩))
  simpa using he

lemma damped (hz : 0 ≤ z.re) (hc : c ≤ 1) (ht : 0 < t) :
    exp (-t) * exp (z.re*(c*t)) ≤ exp ((z.re-1)*t) := by
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht.le hc) hz]

end Kernel

end Subthree.Marginal.Extreme
