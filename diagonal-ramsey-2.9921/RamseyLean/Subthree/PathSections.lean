import Subthree.PathWindow

/-! Generate events on tuples of infinite marks by events referring to a common finite prefix. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {J : Type} [Fintype J]

def heads (s : ℕ) (y : J → Space) : J → Mark s := fun j => cut s (y j)

omit [Fintype J] in
lemma heads_meas (s : ℕ) : Measurable (heads (J := J) s) :=
  Measurable.of_eval fun j => (cut_meas s).comp (measurable_pi_apply j)

def sections (J : Type) (r : ℕ) : Set (Set (J → Space)) :=
  {S | ∃ s, r ≤ s ∧ ∃ A, S = (heads s) ⁻¹' A}

lemma sections_univ (J : Type) (r : ℕ) : Set.univ ∈ sections J r :=
  ⟨r,le_rfl,Set.univ,rfl⟩

lemma sections_inter (J : Type) (r : ℕ) : IsPiSystem (sections J r) := by
  rintro _ ⟨s,hs,A,rfl⟩ _ ⟨t,ht,B,rfl⟩ _
  refine ⟨max s t,hs.trans (le_max_left _ _),
    {y | (fun j => truncate (le_max_left s t) (y j)) ∈ A ∧
      (fun j => truncate (le_max_right s t) (y j)) ∈ B},rfl⟩

lemma sections_generate (J : Type) [Fintype J] (r : ℕ) :
    (inferInstance : MeasurableSpace (J → Space)) = MeasurableSpace.generateFrom (sections J r) := by
  apply le_antisymm
  · have hid : @Measurable (J → Space) (J → Space)
        (MeasurableSpace.generateFrom (sections J r)) _ id := by
      refine @Measurable.of_eval _ _ _ (MeasurableSpace.generateFrom (sections J r)) _ _ ?_
      intro j
      refine @Measurable.of_eval _ _ _ (MeasurableSpace.generateFrom (sections J r)) _ _ ?_
      intro i T _
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨max r i,le_max_left _ _,{y | y j ⟨i,Nat.lt_succ_of_le (le_max_right r i)⟩ ∈ T},rfl⟩
    exact fun _ ht => hid ht
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨s,_,T,rfl⟩
  exact heads_meas s (MeasurableSet.of_discrete)

end Subthree.Frob.Prefix
