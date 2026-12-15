import Subthree.SamplingContour

/-! Estimate each Fourier coefficient by shifting towards the side
where its exponential multiplier decays. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

def modulate (F : ℂ → ℂ) (ξ : ℝ) (z : ℂ) :=
  Complex.exp (((-2*π*ξ:ℝ):ℂ) * z * Complex.I) * F z

lemma modulate_norm (F : ℂ → ℂ) (ξ : ℝ) (z : ℂ) :
    ‖modulate F ξ z‖ = exp (2*π*(ξ*z.im)) * ‖F z‖ := by
  rw [modulate,norm_mul,Complex.norm_exp]
  simp only [Complex.mul_I_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero]
  ring_nf

variable {F : ℂ → ℂ} {t ξ : ℝ}

lemma BandBound.modulation (h : BandBound F t) (ht : ξ*t ≤ 0) :
    BandBound (modulate F ξ) t := by
  refine ⟨fun z hz => DifferentiableAt.mul (by fun_prop) (h.diff z hz),?_⟩
  obtain ⟨C,hc⟩ := h.decay
  refine ⟨C,?_⟩
  intro z hz
  rw [modulate_norm]
  apply (mul_le_of_le_one_left (norm_nonneg _) _).trans (hc z hz)
  apply Real.exp_le_one_iff.mpr
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  rcases Set.mem_uIcc.mp hz with h'|h' <;>
    rcases le_total ξ 0 with hx|hx
  · exact mul_nonpos_of_nonpos_of_nonneg hx h'.1
  · exact (mul_le_mul_of_nonneg_left h'.2 hx).trans ht
  · exact (mul_le_mul_of_nonpos_left h'.1 hx).trans ht
  · exact mul_nonpos_of_nonneg_of_nonpos hx h'.2

def traceFn (F : ℂ → ℂ) (x : ℝ) := F x
def mass (F : ℂ → ℂ) (t : ℝ) := ∫ x, ‖translate F t x‖

lemma on_axis (F : ℂ → ℂ) : translate F 0 = traceFn F := by
  funext x
  simp [translate,traceFn]

lemma modulate_fourier (F : ℂ → ℂ) (ξ : ℝ) :
    𝓕 (traceFn F) ξ = ∫ x, translate (modulate F ξ) 0 x := by
  rw [Real.fourier_real_eq_integral_exp_smul,on_axis]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [smul_eq_mul,traceFn,modulate,Complex.ofReal_mul]
    ring_nf

theorem BandBound.coefficient (h : BandBound F t) (ht : ξ*t ≤ 0) :
    ‖𝓕 (traceFn F) ξ‖ ≤ exp (2*π*(ξ*t)) * mass F t := by
  rw [modulate_fourier,(h.modulation ht).shift]
  apply (norm_integral_le_integral_norm _).trans_eq
  simp only [translate,modulate_norm,im_point,integral_const_mul,mass]


end Sampling

end Subthree.Marginal.Extreme
