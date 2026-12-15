import Subthree.RunRecordGap

/-! An assertion almost everywhere for the intensity holds at each active ordinal almost surely. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}

lemma Paths.each (D : Paths Ω) {p : Space → Prop}
    (h : ∀ᵐ y ∂D.intensity P, p y) (k : ℕ) :
    ∀ᵐ ω ∂P, D.track k ω ≠ 0 → p (D.track k ω) := by
  rw [intensity,ae_restrict_iff' (measurableSet_singleton _).compl,Measure.ae_sum_iff] at h
  exact ae_of_ae_map (D.track_meas k).aemeasurable (h k)

lemma event_convergence {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    MeasurableSet {ω | Tendsto (fun n => f n ω) atTop (𝓝 (g ω))} := by
  have he : {ω | Tendsto (fun n => f n ω) atTop (𝓝 (g ω))} =
      {ω | Tendsto (fun n => f n ω - g ω) atTop (𝓝 0)} := by
    ext ω
    exact tendsto_iff_norm_sub_tendsto_zero.trans tendsto_zero_iff_norm_tendsto_zero.symm
  rw [he]
  exact measurableSet_tendsto _ (f := fun n ω => f n ω - g ω) fun n => (hf n).sub hg

end Subthree.Frob.Prefix
