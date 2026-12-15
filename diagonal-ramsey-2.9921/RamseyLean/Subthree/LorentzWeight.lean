import Subthree.SampleScale

/-! Analytic continuation and normalization of the Fourier weight. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

def lorentz (z : ℂ) : ℂ := (1/4 + z^2)⁻¹
def margin (y : ℝ) := 1-4*y^2

lemma mass_weight : (∫ x, Kernel.weight x) = 2*π := by
  have he := Kernel.cauchy 0
  simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,abs_zero,neg_zero,
    zero_div,exp_zero,integral_complex_ofReal] at he
  exact Complex.ofReal_injective he

lemma lorentz_real (x : ℝ) : lorentz x = (Kernel.weight x:ℂ) := by
  rw [lorentz,Kernel.weight_eq]
  push_cast
  rfl

lemma margin_pos {y : ℝ} (hy : |y| < 1/2) : 0 < margin y := by
  unfold margin
  nlinarith only [sq_abs y,mul_pos (sub_pos.mpr hy) (add_pos_of_pos_of_nonneg
    (by norm_num : (0:ℝ)<1/2) (abs_nonneg y))]

lemma denom_bound (z : ℂ) : margin z.im * (1/4+z.re^2) ≤ ‖1/4+z^2‖ := by
  apply le_trans _ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [Complex.add_re,Complex.div_ofNat_re,Complex.one_re,sq z,Complex.mul_re,margin]
  nlinarith only [sq_nonneg (z.re*z.im)]

variable {z : ℂ}

lemma lorentz_ne (hz : |z.im| < 1/2) : 1/4+z^2 ≠ 0 :=
  norm_pos_iff.mp ((mul_pos (margin_pos hz) (by positivity)).trans_le (denom_bound z))

lemma lorentz_diff (hz : |z.im| < 1/2) : DifferentiableAt ℂ lorentz z :=
  DifferentiableAt.inv (by fun_prop) (lorentz_ne hz)

lemma lorentz_bound (hz : |z.im| < 1/2) :
    ‖lorentz z‖ ≤ (margin z.im)⁻¹ * Kernel.weight z.re := by
  rw [lorentz,norm_inv,Kernel.weight_eq,← mul_inv]
  exact inv_anti₀ (mul_pos (margin_pos hz) (by positivity)) (denom_bound z)


end Sampling

end Subthree.Marginal.Extreme
