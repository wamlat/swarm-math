import Subthree.PathRange

/-! The mean counting measure is a sum of the laws of the individual tracks away from zero. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}

def Paths.intensity (D : Paths Ω) (P : Measure Ω) : Measure Space :=
  (Measure.sum fun k => P.map (D.track k)).restrict {0}ᶜ

lemma Paths.intensity_zero (D : Paths Ω) (P : Measure Ω) : D.intensity P {0} = 0 := by
  rw [intensity,Measure.restrict_apply (measurableSet_singleton _),Set.inter_compl_self,measure_empty]

lemma visible_nonzero (r : ℕ) : visible r ⊆ ({0} : Set Space)ᶜ :=
  visible_union ▸ Set.subset_iUnion visible r

lemma Paths.on_visible (D : Paths Ω) (P : Measure Ω) (r : ℕ) :
    (D.intensity P).restrict (visible r) =
      (Measure.sum fun k => P.map (D.track k)).restrict (visible r) := by
  rw [intensity,Measure.restrict_restrict (visible_meas r),
    Set.inter_eq_self_of_subset_left (visible_nonzero r)]

lemma Paths.lintegral (D : Paths Ω) (P : Measure Ω) {f : Space → ℝ≥0∞}
    (hf : Measurable f) (hz : f 0 = 0) :
    ∫⁻ y, f y ∂D.intensity P = ∫⁻ ω, ∑' k, f (D.track k ω) ∂P := by
  have he : ({0} : Set Space)ᶜ.indicator f = f := by
    ext y
    by_cases hy : y = 0
    · simp [hy,hz]
    exact Set.indicator_of_mem hy _
  rw [intensity,← lintegral_indicator (measurableSet_singleton _).compl,he,
    lintegral_sum_measure,lintegral_tsum (f := fun k ω => f (D.track k ω))
      (fun k => (hf.comp (D.track_meas k)).aemeasurable)]
  exact tsum_congr fun k => lintegral_map hf (D.track_meas k)

end Subthree.Frob.Prefix
