import Subthree.PathIntegral

/-! Finite intensity of each prefix and a sigma finite measure on the whole mark space. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}

structure Paths.Law (D : Paths Ω) (P : Measure Ω) : Prop where
  size : ∀ r, Integrable (fun ω => ((D.data ω r).size:ℝ)) P
  factorials : ∀ r, Poisson.FactorialLaw P (counts D.data r)

lemma Paths.Law.finite (h : D.Law P) (r : ℕ) : D.intensity P (visible r) < ⊤ := by
  rw [D.visible_mass]
  simpa only [ENNReal.ofReal_natCast] using (h.size r).lintegral_lt_top

lemma Paths.Law.sigma (h : D.Law P) : SigmaFinite (D.intensity P) := by
  refine ⟨⟨⟨fun r => visible r ∪ {0},fun _ => Set.mem_univ _,?_,?_⟩⟩⟩
  · intro r
    apply lt_of_le_of_lt (measure_union_le _ _)
    rw [D.intensity_zero,add_zero]
    exact h.finite r
  rw [← Set.iUnion_union,visible_union,Set.compl_union_self]

lemma Paths.intensity_meas (D : Paths Ω) : Measurable (D.intensity) := by
  apply Measure.measurable_of_measurable_coe
  intro S hs
  have hm := hs.inter (measurableSet_singleton (0:Space)).compl
  simp only [intensity,Measure.restrict_apply hs,Measure.sum_apply _ hm]
  exact Measurable.tsum fun k =>
    (Measure.measurable_coe hm).comp (Measure.measurable_map _ (D.track_meas k))

end Subthree.Frob.Prefix
