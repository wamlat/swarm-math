import Subthree.PathSections

/-! For finite measures it suffices to compare single prefix values at every sufficiently large length. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {J : Type} [Fintype J]

def box (a : J → Mark s) : Set (J → Space) := heads s ⁻¹' {a}

omit [Fintype J] in
lemma mem_box (a : J → Mark s) (y : J → Space) :
    y ∈ box a ↔ ∀ j, cut s (y j) = a j :=
  funext_iff

lemma box_meas (a : J → Mark s) : MeasurableSet (box a) :=
  heads_meas s (measurableSet_singleton a)

omit [Fintype J] in
lemma box_eq (a : J → Mark s) : box a = Set.univ.pi (fun j => cylinder (a j)) := by
  ext y
  rw [mem_box,Set.mem_pi]
  exact ⟨fun h j _ => h j,fun h j => h j (Set.mem_univ _)⟩

theorem box_ext {μ ν : Measure (J → Space)} [IsFiniteMeasure μ] (r : ℕ)
    (he : ∀ s, r ≤ s → ∀ a : J → Mark s, μ (box a) = ν (box a)) : μ = ν := by
  apply Measure.ext_of_generateFrom_of_iUnion (sections J r) (fun _ => Set.univ)
    (sections_generate J r) (sections_inter J r) (by
      apply Set.eq_univ_of_forall
      exact fun _ => Set.mem_iUnion.mpr ⟨0,Set.mem_univ _⟩) (fun _ => sections_univ _ _)
    (fun _ => measure_ne_top _ _)
  rintro _ ⟨s,hs,A,rfl⟩
  have hm : μ.map (heads s) = ν.map (heads s) := by
    apply Measure.ext_of_singleton
    intro a
    rw [Measure.map_apply (heads_meas s) (measurableSet_singleton _),
      Measure.map_apply (heads_meas s) (measurableSet_singleton _)]
    exact he s hs a
  rw [← Measure.map_apply (heads_meas s) (MeasurableSet.of_discrete (s := A)),hm,
    Measure.map_apply (heads_meas s) MeasurableSet.of_discrete]

end Subthree.Frob.Prefix
