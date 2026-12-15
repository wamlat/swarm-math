import Subthree.LaplaceCrossing
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! After an exponential tilt the derivative of the transform has
at most one crossing from negative to positive. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Turns

variable {f : ℝ → ℝ} {x y b : ℝ}

def adjust (f : ℝ → ℝ) (a t : ℝ) := (t-a)*f t

lemma tilt (hs : SignOrder f (Ioi 0)) : ∃ a, ¬ Falls (adjust f a) := by
  let S := {u | 0 < u ∧ f u < 0}
  by_cases hn : S.Nonempty
  · have hl : BddBelow S := ⟨0,fun _ h => h.1.le⟩
    refine ⟨sInf S,?_⟩
    rintro ⟨u,v,hu,huv,h₁,h₂⟩
    have h : sInf S < u := by
      by_contra! h
      have he : 0 ≤ f u := by
        by_contra! hk
        have hb := le_antisymm h (csInf_le hl (show u ∈ S from ⟨hu,hk⟩))
        simp [adjust,hb] at h₁
      exact h₁.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) he)
    obtain ⟨w,hw,hw'⟩ := exists_lt_of_csInf_lt hn h
    have hp : 0 < f u := pos_of_mul_pos_right h₁ (sub_nonneg.mpr h.le)
    have hm : f v < 0 := neg_of_mul_neg_right h₂ (sub_nonneg.mpr (h.trans huv).le)
    exact hs hw.1 hu (hu.trans huv) hw' huv hw.2 hp hm
  refine ⟨0,?_⟩
  rintro ⟨u,v,hu,huv,_,h⟩
  exact hn ⟨v,hu.trans huv,neg_of_mul_neg_right h (sub_nonneg.mpr (hu.trans huv).le)⟩

lemma adjust_ne (hf : ¬ f =ᵐ[ray] 0) (a : ℝ) : ¬ adjust f a =ᵐ[ray] 0 := by
  intro h
  apply hf
  filter_upwards [h,ray_ne a] with t ht he
  exact (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr he)

structure Good (f : ℝ → ℝ) (b : ℝ) : Prop where
  meas : Measurable f
  nonzero : ¬ f =ᵐ[ray] 0
  signs : SignOrder f (Ioi 0)
  finite : ∀ x < b, Integrable (sample f x) ray
  moment : ∀ x < b, Integrable (sample (adjust f 0) x) ray

def scaled (f : ℝ → ℝ) (a x : ℝ) := exp (-a*x) * L f x

namespace Good
variable (h : Good f b)
include h

lemma adjusted (a : ℝ) (hx : x < b) : Integrable (sample (adjust f a) x) ray := by
  have e : sample (adjust f a) x = fun t => sample (adjust f 0) x t - a * sample f x t := by
    ext t; unfold sample adjust; ring
  rw [e]
  exact (h.moment _ hx).sub ((h.finite _ hx).const_mul _)

lemma deriv (hx : x < b) : HasDerivAt (L f) (L (adjust f 0) x) x := by
  obtain ⟨z,hxz,hz⟩ := exists_between hx
  have hf := h.meas
  have hg (s : ℝ) : AEStronglyMeasurable (sample f s) ray := by
    unfold sample; fun_prop
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ray)
    (F := sample f) (F' := sample (adjust f 0)) (bound := fun t => ‖sample (adjust f 0) z t‖)
    (Iio_mem_nhds hxz) (Eventually.of_forall hg) (h.finite _ hx)
    (h.moment _ hx).aestronglyMeasurable (by
      filter_upwards [on_ray] with t ht y hy
      unfold sample
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (exp_pos _).le,
        Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_lt hy) ht.le)) (norm_nonneg _))
    (h.moment _ hz).norm (Eventually.of_forall fun t y _ => by
      unfold sample adjust
      convert (((hasDerivAt_id' y).mul_const t).exp.const_mul (f t)) using 1
      ring)).2

lemma derivative (a : ℝ) (hx : x < b) :
    HasDerivAt (scaled f a) (exp (-a*x) * L (adjust f a) x) x := by
  have he : L (adjust f a) x = L (adjust f 0) x - a * L f x := by
    unfold L
    rw [← integral_const_mul,← integral_sub (h.moment _ hx) ((h.finite _ hx).const_mul _)]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by unfold sample adjust; ring
  rw [he]
  convert (((hasDerivAt_id' x).const_mul (-a)).exp.fun_mul (h.deriv hx)) using 1
  · rfl
  · ring

end Good

end Turns

end Subthree.Marginal.Extreme
