import Subthree.SamplingStrip

/-! Shift the line of integration inside a closed band, passing to
the limit in Cauchy's rectangle formula. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

variable {F : ℂ → ℂ} {t : ℝ}

lemma BandBound.vertical_neg (h : BandBound F t) :
    Tendsto (fun x => vertical F t (-x)) atTop (𝓝 0) := by
  obtain ⟨C,hc⟩ := h.decay
  apply squeeze_zero_norm (fun x => ?_) (show
    Tendsto (fun x => C*Kernel.weight x * |t-0|) atTop (𝓝 0) from
      by simpa using (weight_limit.const_mul C).mul_const |t-0|)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  simpa only [translate,re_point,weight_even] using hc (((-x:ℝ):ℂ)+y*Complex.I) (by
    rw [im_point]
    exact uIoc_subset_uIcc hy)

def along (F : ℂ → ℂ) (t R : ℝ) := ∫ x in -R..R, translate F t x

lemma BandBound.rectangle (h : BandBound F t) (R : ℝ) :
    along F 0 R - along F t R + Complex.I * vertical F t R -
      Complex.I * vertical F t (-R) = 0 := by
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ⟨-R,0⟩ ⟨R,t⟩ (fun z hz => (h.diff z hz.2).differentiableWithinAt)
  exact he

theorem BandBound.shift (h : BandBound F t) :
    (∫ x, translate F 0 x) = ∫ x, translate F t x := by
  have ha (y : ℝ) (hy : y ∈ uIcc 0 t) :
      Tendsto (along F y) atTop (𝓝 (∫ x, translate F y x)) :=
    intervalIntegral_tendsto_integral (h.int hy) tendsto_neg_atTop_atBot tendsto_id
  have he := ((((ha 0 left_mem_uIcc).sub (ha t right_mem_uIcc)).add
    (h.vertical_limit.const_mul Complex.I)).sub (h.vertical_neg.const_mul Complex.I))
  simp only [h.rectangle,mul_zero,add_zero,sub_zero] at he
  exact sub_eq_zero.mp (tendsto_nhds_unique he tendsto_const_nhds)


end Sampling

end Subthree.Marginal.Extreme
