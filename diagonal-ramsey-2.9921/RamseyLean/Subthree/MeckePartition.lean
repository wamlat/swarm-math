import Subthree.MeckeInsert

/-! Split a joint integral over the countable partition by the heads of the selected tuple. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}

lemma boxes_sum (s : ℕ) (μ : Measure (Ω × (Fin k → Space)))
    (f : Ω × (Fin k → Space) → ℝ≥0∞) :
    ∫⁻ z, f z ∂μ =
      ∑' a : Fin k → Mark s, ∫⁻ z in Prod.snd ⁻¹' box a, f z ∂μ := by
  let A := fun a : Fin k → Mark s => (Prod.snd : Ω × (Fin k → Space) → _) ⁻¹' box a
  have he : ⋃ a, A a = Set.univ :=
    Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr ⟨heads s z.2,rfl⟩
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro a b hn
    exact Set.disjoint_left.mpr fun _ ha hb => hn (Eq.trans (Eq.symm ha) hb)
  have ht := lintegral_iUnion (μ := μ)
    (fun a => (box_meas a).preimage measurable_snd) hd f
  rw [show (⋃ a : Fin k → Mark s, (Prod.snd : Ω × (Fin k → Space) → _) ⁻¹' box a) = _ from he,
    Measure.restrict_univ] at ht
  exact ht

lemma product_box [IsFiniteMeasure P] (ν : Measure (Fin k → Space)) [IsFiniteMeasure ν]
    (a : Fin k → Mark s) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in Prod.snd ⁻¹' box a, f z.1 ∂P.prod ν =
      ν (box a) * ∫⁻ ω, f ω ∂P := by
  rw [show ((Prod.snd : Ω × (Fin k → Space) → _) ⁻¹' box a) = Set.univ ×ˢ box a from
    Set.ext fun _ => (and_iff_right (Set.mem_univ _)).symm,← Measure.prod_restrict,
    Measure.restrict_univ,lintegral_prod_symm (fun z => f z.1) (hf.comp measurable_fst).aemeasurable]
  dsimp only
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,mul_comm]

end Subthree.Frob.Prefix
