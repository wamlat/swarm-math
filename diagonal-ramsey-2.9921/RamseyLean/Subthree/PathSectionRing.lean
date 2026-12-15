import Subthree.RunTotalsPassage

/-! Finite mark sections with a common lower bound on their depth form a ring of measurable sets. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {I H : Type}

lemma sections_ring (I : Type) (r : ℕ) : IsSetRing (sections I r) := by
  refine ⟨⟨r,le_rfl,∅,rfl⟩,?_,?_⟩
  · rintro _ _ ⟨s,hs,A,rfl⟩ ⟨t,ht,B,rfl⟩
    exact ⟨max s t,hs.trans (le_max_left _ _),
      {y | (fun j => truncate (le_max_left s t) (y j)) ∈ A ∨
        (fun j => truncate (le_max_right s t) (y j)) ∈ B},rfl⟩
  rintro _ _ ⟨s,hs,A,rfl⟩ ⟨t,ht,B,rfl⟩
  exact ⟨max s t,hs.trans (le_max_left _ _),
    {y | (fun j => truncate (le_max_left s t) (y j)) ∈ A ∧
      (fun j => truncate (le_max_right s t) (y j)) ∉ B},rfl⟩

lemma section_meas [Fintype I] {B : Set (I → Space)} (h : B ∈ sections I r) :
    MeasurableSet B := by
  obtain ⟨s,_,A,rfl⟩ := h
  exact heads_meas s MeasurableSet.of_discrete

end Subthree.Frob.Prefix
