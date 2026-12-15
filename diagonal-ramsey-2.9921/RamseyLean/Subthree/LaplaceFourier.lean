import Subthree.FourierIntegral
import Mathlib.Analysis.Fourier.Inversion

/-! Fourier transform of the exponential of minus the absolute value,
with the scaling used by the frequency integral. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

open scoped FourierTransform

def bell (x : ℝ) : ℂ := (exp (-π*|x|) : ℂ)
def wave (a : ℂ) (x : ℝ) := Complex.exp (a*x) * bell x

variable {a : ℂ}

lemma wave_left {x : ℝ} (h : x ≤ 0) :
    wave a x = Complex.exp ((a+π)*x) := by
  rw [wave,bell,abs_of_nonpos h,neg_mul_neg,Complex.ofReal_exp,← Complex.exp_add,
    Complex.ofReal_mul,add_mul]

lemma wave_right {x : ℝ} (h : 0 < x) :
    wave a x = Complex.exp ((a-π)*x) := by
  rw [wave,bell,abs_of_pos h,Complex.ofReal_exp,← Complex.exp_add,Complex.ofReal_mul,
    Complex.ofReal_neg,sub_mul,neg_mul,sub_eq_add_neg]

lemma wave_integrable (ha : a.re = 0) : Integrable (wave a) := by
  rw [← integrableOn_univ,← (show Set.Iic (0:ℝ) ∪ Set.Ioi 0 = Set.univ from Set.Iic_union_Ioi),integrableOn_union]
  have hl : 0 < (a+π).re := by simpa [ha] using pi_pos
  have hr : (a-π).re < 0 := by simp [ha,pi_pos]
  constructor
  · apply (integrableOn_exp_mul_complex_Iic hl 0).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    exact (wave_left hx).symm
  apply (integrableOn_exp_mul_complex_Ioi hr 0).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (wave_right hx).symm

lemma wave_integral (ha : a.re = 0) :
    (∫ x, wave a x) = 1/(a+π) - 1/(a-π) := by
  have hl : 0 < (a+π).re := by simpa [ha] using pi_pos
  have hr : (a-π).re < 0 := by simp [ha,pi_pos]
  rw [← integral_add_compl (measurableSet_Iic (a := (0:ℝ))) (wave_integrable ha),
    Set.compl_Iic]
  rw [setIntegral_congr_fun measurableSet_Iic
        (show Set.EqOn (wave a) (fun x : ℝ => Complex.exp ((a+π)*x)) (Set.Iic 0)
          from fun _ hx => wave_left hx),
      setIntegral_congr_fun measurableSet_Ioi
        (show Set.EqOn (wave a) (fun x : ℝ => Complex.exp ((a-π)*x)) (Set.Ioi 0)
          from fun _ hx => wave_right hx),
      integral_exp_mul_complex_Iic hl,integral_exp_mul_complex_Ioi hr]
  simp [sub_eq_add_neg,neg_div]

lemma bell_int : Integrable bell := by
  rw [show bell = wave 0 by ext x; simp [wave]]
  exact wave_integrable rfl

lemma bell_cont : Continuous bell := by unfold bell; fun_prop

end Kernel

end Subthree.Marginal.Extreme
