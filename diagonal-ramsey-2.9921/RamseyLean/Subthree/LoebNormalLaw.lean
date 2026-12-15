import Subthree.LoebNormalSeries

/-! A probability law with the centred Gaussian moment recurrence is the Gaussian with that variance. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {v : ℝ}

lemma NormalRec.char_pos (h : NormalRec ρ v) (hv : 0 ≤ v) {t : ℝ} (ht : 0 < t) :
    charFun ρ t = charFun (gaussianReal 0 v.toNNReal) t := by
  have hp : Tendsto (Wick.trunc (Wick.raw ρ) t) atTop
      (𝓝 (charFun (gaussianReal 0 v.toNNReal) t)) := by
    have he : charFun (gaussianReal 0 v.toNNReal) t = (Real.exp (-t^2/2*v) : ℂ) := by
      rw [charFun_gaussianReal,Real.coe_toNNReal _ hv,Complex.ofReal_exp]
      push_cast
      congr 1
      ring
    rw [he]
    apply (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Wick.partialExp_limit (-t^2/2*v))).congr
    exact fun i => (h.trunc t i).symm
  have hz := le_of_tendsto_of_tendsto (hp.const_sub (charFun ρ t)).norm (h.error t)
    ((eventually_gt_atTop 0).mono fun _ h₀ => Wick.trunc_bound h.lp ht h₀)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

theorem NormalRec.normal (h : NormalRec ρ v) (hv : 0 ≤ v) :
    ρ = gaussianReal 0 v.toNNReal := by
  apply Measure.ext_of_charFun
  funext t
  rcases lt_trichotomy t 0 with ht|ht|ht
  · have he := congrArg (starRingEnd ℂ) (h.char_pos hv (neg_pos.mpr ht))
    simpa only [charFun_neg,starRingEnd_self_apply] using he
  · subst t
    simp
  exact h.char_pos hv ht

end Subthree.Frob.Loeb
