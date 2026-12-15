import Subthree.MeckeView

/-! Events observed at a finite depth form a generating intersection system for configurations. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}

def View.events (Ξ : Type) [MeasurableSpace Ξ] (k : ℕ) : Set (Set (View Ξ k)) :=
  {S | ∃ s, ∃ B, MeasurableSet B ∧ S = read s ⁻¹' B}

instance : MeasurableSpace (View Ξ k) := MeasurableSpace.generateFrom (View.events Ξ k)

lemma View.read_meas (s : ℕ) : Measurable (read (Ξ := Ξ) (k := k) s) :=
  fun B hb => MeasurableSpace.measurableSet_generateFrom ⟨s,B,hb,rfl⟩

lemma View.meas {X : Ω → View Ξ k} (hx : ∀ s, Measurable (read s ∘ X)) :
    Measurable X := by
  apply measurable_generateFrom
  rintro _ ⟨s,B,hb,rfl⟩
  exact hx s hb

lemma View.events_inter (Ξ : Type) [MeasurableSpace Ξ] (k : ℕ) : IsPiSystem (events Ξ k) := by
  rintro _ ⟨s,A,ha,rfl⟩ _ ⟨t,B,hb,rfl⟩ _
  have hs := le_max_left s t
  have ht := le_max_right s t
  refine ⟨max s t,shorten hs ⁻¹' A ∩ shorten ht ⁻¹' B,
    (shorten_meas hs ha).inter (shorten_meas ht hb),?_⟩
  ext x
  simp only [Set.mem_preimage,Set.mem_inter_iff,shorten_read]

theorem View.law_eq {μ ν : Measure (View Ξ k)} [IsFiniteMeasure μ] (r : ℕ)
    (he : ∀ s, r ≤ s → μ.map (read s) = ν.map (read s)) : μ = ν := by
  apply Measure.ext_of_generateFrom_of_iUnion (events Ξ k) (fun _ => Set.univ) rfl
    (events_inter Ξ k) (Set.eq_univ_of_forall fun _ => Set.mem_iUnion.mpr ⟨0,Set.mem_univ _⟩)
    (fun _ => ⟨0,Set.univ,MeasurableSet.univ,rfl⟩) (fun _ => measure_ne_top _ _)
  rintro _ ⟨s,B,hb,rfl⟩
  have h := le_max_right r s
  have hx : read (Ξ := Ξ) (k := k) s = shorten h ∘ read (max r s) :=
    (funext (shorten_read h)).symm
  rw [hx,Set.preimage_comp,← Measure.map_apply (read_meas _) (shorten_meas h hb),
    he _ (le_max_left _ _),Measure.map_apply (read_meas _) (shorten_meas h hb)]

end Subthree.Frob.Prefix
