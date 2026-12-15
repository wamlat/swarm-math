import Subthree.RunTotalEnvelope

/-! The finite set of ordered assignments selected by a measurable mark event is measurable as a function of the outcome. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}

lemma Paths.marked_event (D : Paths Ω) (r : ℕ) {B : Set (Fin k → Space)}
    (hb : MeasurableSet B) (T : Finset (Fin k → ℕ)) :
    MeasurableSet {ω | D.marked r B ω = T} := by
  simp only [Finset.ext_iff,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro a
  have he : MeasurableSet {ω | a ∈ D.marked r B ω} := by
    simp only [marked,mem_markedChoices,mem_range,Set.ofPred_and,Set.ofPred_forall]
    apply MeasurableSet.inter _ ((D.positions_meas a) hb)
    apply MeasurableSet.inter _ (MeasurableSet.const _)
    apply MeasurableSet.iInter
    intro l
    exact measurableSet_lt measurable_const
      ((measurable_of_countable Snapshot.size).comp ((measurable_pi_apply r).comp D.meas))
  by_cases h : a ∈ T
  · simpa only [h,iff_true] using! he
  simpa only [h,iff_false] using! he.compl

end Subthree.Frob.Prefix
