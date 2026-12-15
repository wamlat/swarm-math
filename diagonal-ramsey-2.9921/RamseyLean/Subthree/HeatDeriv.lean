import Subthree.HeatFourier
import Subthree.InverseLinear

/-! The term linear in frequency yields a linear factor times the
heat kernel. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

variable {D : ℝ}

lemma derivative_int (A : ℝ → ℂ) (x u : ℝ) :
    HasDerivAt (fun t => integrand A t u)
      (integrand (fun v => A v * freq v) x u) x := by
  have he := ((((hasDerivAt_id' (x:ℂ)).const_mul (u:ℂ)).mul_const Complex.I).cexp.const_mul
    (A u)).real_of_complex
  simp only [integrand,oscillation,Complex.ofReal_mul,freq]
  convert he using 1
  congr 1
  ring

lemma read_deriv {A : ℝ → ℂ} (ha : Integrable A)
    (hf : Integrable (fun u => A u * freq u)) (x : ℝ) :
    HasDerivAt (readout A) (readout (fun u => A u * freq u) x) x :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := integrand A) (F' := integrand (fun u => A u * freq u)) (μ := volume)
    (x₀ := x) (bound := fun u => ‖A u * freq u‖) (s := Set.univ)
    Filter.univ_mem (Eventually.of_forall fun t => int_meas ha t)
    (int_int ha x) (int_meas hf x) (Eventually.of_forall fun u t _ => int_bound _ t u)
    hf.norm (Eventually.of_forall fun u t _ => derivative_int A t u)).2

lemma heat_deriv (D x : ℝ) : HasDerivAt (heat D) (-(x/(2*D))*heat D x) x := by
  convert (((((hasDerivAt_id' x).pow 2).neg.div_const (4*D)).exp).const_mul
    (Real.sqrt (π/D))) using 1
  · rfl
  simp only [heat,Pi.neg_apply,Pi.pow_apply]
  ring

lemma damp_first (hd : 0 < D) (x : ℝ) :
    readout (fun u => damper D u * freq u) x = -(x/(2*D))*heat D x := by
  have hh := read_deriv (damp_int hd) (damp_linear hd) x
  rw [damp_read hd] at hh
  exact hh.unique (heat_deriv D x)


end Inverse

end Subthree.Marginal.Extreme
