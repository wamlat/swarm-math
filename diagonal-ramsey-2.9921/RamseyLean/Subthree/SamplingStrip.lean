import Subthree.SegmentBridge
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Analytic inputs to the trapezoidal rule. The sign of the
imaginary shift may be chosen separately for each coefficient. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

def translate (F : ℂ → ℂ) (y x : ℝ) := F (x+(y:ℂ)*Complex.I)

structure BandBound (F : ℂ → ℂ) (t : ℝ) : Prop where
  diff : ∀ z : ℂ, z.im ∈ uIcc 0 t → DifferentiableAt ℂ F z
  decay : ∃ C : ℝ, ∀ z : ℂ, z.im ∈ uIcc 0 t → ‖F z‖ ≤ C * Kernel.weight z.re

lemma weight_even (x : ℝ) : Kernel.weight (-x) = Kernel.weight x := by
  rw [Kernel.weight_eq,Kernel.weight_eq,neg_sq]

lemma weight_limit : Tendsto Kernel.weight atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => 1/4+x^2) atTop atTop :=
    tendsto_atTop_mono (f := fun x : ℝ => x^2)
      (fun _ => le_add_of_nonneg_left (by norm_num)) (tendsto_pow_atTop (by decide))
  simp_rw [show Kernel.weight = (fun x : ℝ => (1/4+x^2)⁻¹) from funext Kernel.weight_eq]
  exact he.inv_tendsto_atTop

lemma re_point (x y : ℝ) : ((x:ℂ)+y*Complex.I).re = x := by simp
lemma im_point (x y : ℝ) : ((x:ℂ)+y*Complex.I).im = y := by simp

variable {F : ℂ → ℂ} {t y : ℝ}

lemma BandBound.cont (h : BandBound F t) (hy : y ∈ uIcc 0 t) :
    Continuous (translate F y) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (h.diff _ (by rwa [im_point x y])).continuousAt.comp
    (show Continuous (fun u : ℝ => (u:ℂ)+y*Complex.I) by fun_prop).continuousAt

lemma BandBound.int (h : BandBound F t) (hy : y ∈ uIcc 0 t) :
    Integrable (translate F y) := by
  obtain ⟨C,hc⟩ := h.decay
  apply (Kernel.weight_int.const_mul C).mono' (h.cont hy).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  simpa only [translate,re_point] using hc ((x:ℂ)+y*Complex.I) (by rwa [im_point])

def vertical (F : ℂ → ℂ) (t x : ℝ) :=
  ∫ y in (0:ℝ)..t, translate F y x

lemma BandBound.vertical_limit (h : BandBound F t) :
    Tendsto (vertical F t) atTop (𝓝 0) := by
  obtain ⟨C,hc⟩ := h.decay
  apply squeeze_zero_norm (fun x => ?_) (show
    Tendsto (fun x => C*Kernel.weight x * |t-0|) atTop (𝓝 0) from
      by simpa using (weight_limit.const_mul C).mul_const |t-0|)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  simpa only [translate,re_point] using hc ((x:ℂ)+y*Complex.I) (by
    rw [im_point]
    exact uIoc_subset_uIcc hy)


end Sampling

end Subthree.Marginal.Extreme
