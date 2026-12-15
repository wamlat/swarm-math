import Subthree.SampleBoundary

/-! The real part of the shifted denominator gives an integral
bound of two when the shift is at most 43/100. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

open Kernel

def theta : ℝ := 43/100
lemma theta_pos : 0 < theta := by norm_num [theta]
lemma theta_lt : theta < 1/2 := by norm_num [theta]

lemma shifted_lorentz {z : ℂ} (hz : |z.im| ≤ theta) :
    ‖lorentz z‖ ≤ 4 * weight (2*z.re) := by
  have hv := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs,theta] at hv
  have he : (1/4+(2*z.re)^2)/4 ≤ ‖1/4+z^2‖ := by
    apply le_trans _ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    rw [Complex.add_re,Complex.div_ofNat_re,Complex.one_re,sq z,Complex.mul_re]
    nlinarith only [hv]
  rw [lorentz,norm_inv,weight_eq]
  apply (inv_anti₀ (by positivity) he).trans_eq
  rw [inv_div,div_eq_mul_inv]

lemma twice_weight : (∫ x : ℝ, weight (2*x)) = π := by
  rw [Measure.integral_comp_mul_left,mass_weight,smul_eq_mul,abs_of_pos (by norm_num)]
  ring

variable (p : Form) {d e : Data} {W V t : ℝ}

lemma shifted_density (hd : d.Fits W) (he : e.Fits V) {z : ℂ} (hz : |z.im| ≤ theta) :
    ‖density p d e z‖ ≤ ((2*π)⁻¹ * 4 * exp (major p W V z.im)) * weight (2*z.re) := by
  rw [density,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Complex.norm_exp]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (shifted_lorentz hz) (by positivity : 0 ≤ (2*π)⁻¹))
    (exp_le_exp.mpr (exponent_bound p hd he (hz.trans_lt theta_lt))) (exp_pos _).le
    (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (weight_pos _).le))).trans_eq
  ring

set_option maxHeartbeats 500000 in
theorem tight_mass (hd : d.Fits W) (he : e.Fits V) (ht : |t| ≤ theta) :
    mass (density p d e) t ≤ 2 * exp (major p W V t) := by
  have hi := (density_band p hd he (ht.trans_lt theta_lt)).int right_mem_uIcc
  have hw : Integrable (fun x : ℝ => weight (2*x)) :=
    weight_int.comp_mul_left' (by norm_num : (2:ℝ) ≠ 0)
  apply le_trans (b := ∫ x : ℝ, ((2*π)⁻¹ * 4 * exp (major p W V t)) * weight (2*x))
  · apply integral_mono hi.norm (hw.const_mul _)
    intro x
    simpa only [translate,re_point,im_point] using shifted_density p hd he
      (z := (x:ℂ)+t*Complex.I) (by rwa [im_point])
  rw [integral_const_mul,twice_weight]
  exact le_of_eq (by field_simp; ring)


end Sampling

end Subthree.Marginal.Extreme
