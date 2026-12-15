import Subthree.HeatStep
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Fourier transform of the Gaussian with the convention used here. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def damper (D u : ℝ) : ℂ := (exp (-D*u^2):ℂ)
def freq (u : ℝ) := (u:ℂ)*Complex.I

variable {D : ℝ}

lemma damp_int (hd : 0 < D) : Integrable (damper D) :=
  (integrable_exp_neg_mul_sq hd).ofReal

lemma damp_linear (hd : 0 < D) : Integrable (fun u => damper D u * freq u) := by
  have hi : Integrable (fun u : ℝ => u*exp (-D*u^2)) := by
    simpa only [Real.rpow_one] using integrable_rpow_mul_exp_neg_mul_sq hd (s := 1) (by norm_num)
  convert (hi.ofReal.mul_const Complex.I) using 1
  funext u
  change damper D u * freq u = ((u*exp (-D*u^2):ℝ):ℂ) * Complex.I
  rw [damper,freq,Complex.ofReal_mul]
  ring_nf

lemma read_complex {A : ℝ → ℂ} (ha : Integrable A) (x : ℝ) :
    readout A x = (∫ u, A u * oscillation x u).re := by
  have hi : Integrable (fun u => A u * oscillation x u) := by
    apply ha.norm.mono' (ha.aestronglyMeasurable.mul (osc_cont x).aestronglyMeasurable)
    exact Eventually.of_forall fun u => by simp [osc_norm]
  exact integral_re hi

lemma damp_integral (hd : 0 < D) (x : ℝ) :
    (∫ u, damper D u * oscillation x u) = (heat D x:ℂ) := by
  have he := integral_cexp_quadratic (b := -(D:ℂ)) (by simpa using hd)
    ((x:ℂ)*Complex.I) 0
  have hi (u : ℝ) : damper D u * oscillation x u =
      Complex.exp (-(D:ℂ)*(u:ℂ)^2 + (x:ℂ)*Complex.I*u + 0) := by
    rw [damper,oscillation,Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  simp_rw [hi]
  rw [he,heat,Complex.ofReal_mul,Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity : 0 ≤ π/D),
    Complex.ofReal_exp,mul_pow,Complex.I_sq,neg_neg]
  push_cast
  ring_nf

lemma damp_read (hd : 0 < D) : readout (damper D) = heat D := by
  ext x
  rw [read_complex (damp_int hd),damp_integral hd,Complex.ofReal_re]


end Inverse

end Subthree.Marginal.Extreme
