import Subthree.MeckeExtra

/-! The original and augmented configurations are measurable as functions of outcome and tuple. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}

lemma Paths.original_meas (D : Paths Ω) (hg : Measurable G) :
    Measurable (D.original (k := k) G) := by
  apply View.meas
  intro s
  exact (hg.comp measurable_fst).prodMk
    (((Measure.measurable_map _ (cut_meas s)).comp ((D.cloud_meas s).comp measurable_fst)).prodMk
      ((heads_meas s).comp measurable_snd))

lemma Paths.inserted_meas (D : Paths Ω) (hg : Measurable G) :
    Measurable (D.inserted (k := k) G) := by
  apply View.meas
  intro s
  have hm : Measurable (fun z : Ω × (Fin k → Space) =>
      D.cloud s z.1 + (scatter z.2).restrict (visible s)) := by
    apply Measure.measurable_of_measurable_coe
    intro T ht
    simp only [Measure.add_apply]
    exact ((Measure.measurable_coe ht).comp ((D.cloud_meas s).comp measurable_fst)).add
      ((Measure.measurable_coe ht).comp ((restrict_meas (visible_meas s)).comp
        (scatter_meas.comp measurable_snd)))
  exact (hg.comp measurable_fst).prodMk
    (((Measure.measurable_map _ (cut_meas s)).comp hm).prodMk ((heads_meas s).comp measurable_snd))

end Subthree.Frob.Prefix
