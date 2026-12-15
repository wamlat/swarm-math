import Subthree.MeckeShift

/-! Events on count arrays can be generated using only finite projections containing a prescribed finite set. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
open ProbabilityTheory
variable {M : J → Ω → ℕ} {b : ℝ}

def project (S : Finset A) (v : A → ℕ) : ↥S → ℕ := fun a => v a.val

lemma project_meas (S : Finset A) : Measurable (project S) :=
  Measurable.of_eval fun a => measurable_pi_apply a.val

def finiteTests (S : Finset A) : Set (Set (A → ℕ)) :=
  {B | ∃ T : Finset A, S ⊆ T ∧ ∃ C, B = project T ⁻¹' C}

lemma tests_inter (S : Finset A) : IsPiSystem (finiteTests S) := by
  rintro _ ⟨T,ht,B,rfl⟩ _ ⟨U,hu,C,rfl⟩ _
  have hT : T ⊆ T ∪ U := subset_union_left
  have hU : U ⊆ T ∪ U := subset_union_right
  exact ⟨T ∪ U,ht.trans hT,{v | (fun a : ↥T => v ⟨a.val,hT a.property⟩) ∈ B ∧
    (fun a : ↥U => v ⟨a.val,hU a.property⟩) ∈ C},rfl⟩

lemma tests_generate (S : Finset A) :
    (inferInstance : MeasurableSpace (A → ℕ)) = MeasurableSpace.generateFrom (finiteTests S) := by
  apply le_antisymm
  · apply MeasurableSpace.pi_eq_generateFrom_projections.le.trans
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨a,B,_,rfl⟩
    exact ⟨insert a S,subset_insert _ _,{v | v ⟨a,mem_insert_self _ _⟩ ∈ B},rfl⟩
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨T,_,B,rfl⟩
  exact project_meas T MeasurableSet.of_discrete

theorem project_ext {P Q : Measure (A → ℕ)} [IsFiniteMeasure P] (S : Finset A)
    (h : ∀ T, S ⊆ T → P.map (project T) = Q.map (project T)) : P = Q := by
  apply Measure.ext_of_generateFrom_of_iUnion (finiteTests S) (fun _ => Set.univ)
    (tests_generate S) (tests_inter S) (Set.eq_univ_of_forall fun _ =>
      Set.mem_iUnion.mpr ⟨0,Set.mem_univ _⟩)
    (fun _ => ⟨S,Subset.rfl,Set.univ,rfl⟩) (fun _ => measure_ne_top _ _)
  rintro _ ⟨T,ht,B,rfl⟩
  rw [← Measure.map_apply (project_meas T) (MeasurableSet.of_discrete (s := B)),h T ht,
    Measure.map_apply (project_meas T) MeasurableSet.of_discrete]

end Subthree.Poisson
