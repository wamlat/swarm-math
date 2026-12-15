import Subthree.HeatOrder

/-! Real linearity of the inverse transform. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

variable {A B : ℝ → ℂ}

lemma read_add (ha : Integrable A) (hb : Integrable B) (x : ℝ) :
    readout (fun u => A u + B u) x = readout A x + readout B x := by
  unfold readout
  rw [← integral_add (int_int ha x) (int_int hb x)]
  exact integral_congr_ae (Eventually.of_forall fun u => by simp [integrand,add_mul])

lemma read_mul (a x : ℝ) (A : ℝ → ℂ) :
    readout (fun u => (a:ℂ) * A u) x = a * readout A x := by
  unfold readout
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u => by
    simp only [integrand,mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero])


end Inverse

end Subthree.Marginal.Extreme
