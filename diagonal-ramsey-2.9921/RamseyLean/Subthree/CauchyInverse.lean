import Subthree.LaplaceFourier

/-! Pointwise inversion with angular frequency. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

open scoped FourierTransform

def freq (u : ℝ) : ℂ := ((-2*π*u:ℝ):ℂ)*Complex.I

lemma freq_re (u : ℝ) : (freq u).re = 0 := by simp [freq]

lemma rational (u : ℝ) :
    1/(freq u + π) - 1/(freq u - π) = ((2*π)⁻¹ * weight u : ℝ) := by
  have hp := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have ha : freq u + π ≠ 0 := fun h => by
    have hh := congrArg Complex.re h
    simp [freq_re,pi_pos.ne'] at hh
  have hb : freq u - π ≠ 0 := fun h => by
    have hh := congrArg Complex.re h
    simp [freq_re,pi_pos.ne'] at hh
  have hc : ((1+(2*u)^2:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hd : (freq u + π) * (freq u - π) = -(π:ℂ)^2 * ((1+(2*u)^2:ℝ):ℂ) := by
    rw [← sq_sub_sq,freq,mul_pow,Complex.I_sq]
    push_cast
    ring
  rw [div_sub_div _ _ ha hb,hd,weight,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_inv]
  rw [Complex.ofReal_ofNat]
  push_cast
  field_simp
  ring

theorem fourier_bell (u : ℝ) : 𝓕 bell u = ((2*π)⁻¹ * weight u : ℝ) := by
  rw [Real.fourier_real_eq_integral_exp_smul,← rational,← wave_integral (freq_re u)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [wave,freq,smul_eq_mul]
    push_cast
    ring_nf

lemma integrable_fourier : Integrable (𝓕 bell) := by
  rw [show 𝓕 bell = (fun u => (((2*π)⁻¹ * weight u : ℝ):ℂ)) from funext fourier_bell]
  exact (weight_int.const_mul _).ofReal

theorem cauchy (d : ℝ) :
    (∫ u : ℝ, ((weight u:ℂ) * Complex.exp (((u*d:ℝ):ℂ)*Complex.I))) =
      ((2*π*exp (-|d|/2):ℝ):ℂ) := by
  have h := bell_int.fourierInv_fourier_eq integrable_fourier (v := d/(2*π)) bell_cont.continuousAt
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at h
  have hb : bell (d/(2*π)) = ((exp (-|d|/2):ℝ):ℂ) := by
    rw [bell,abs_div,abs_of_pos (by positivity : 0 < 2*π)]
    congr 2
    field_simp
  rw [Complex.ofReal_mul,← hb,← h,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by
    have he : -2*π*u * -(d/(2*π)) = u*d := by field_simp
    have hp := Complex.ofReal_ne_zero.mpr (by positivity : 2*π ≠ 0)
    simp only [he,smul_eq_mul,fourier_bell,Complex.ofReal_mul,Complex.ofReal_inv]
    have hp' := Complex.ofReal_ne_zero.mpr pi_pos.ne'
    push_cast
    field_simp

end Kernel

end Subthree.Marginal.Extreme
