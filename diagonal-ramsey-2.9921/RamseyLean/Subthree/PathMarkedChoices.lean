import Subthree.RunOrderedSum

/-! Filter the ordered ordinals by any set of tuple marks, preserving the distinct positions of repeated marks. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}

def markedChoices {I E : Type} (S : Finset I) (f : I → E) (B : Set (Fin k → E)) :=
  (choices S k).filter fun a => f ∘ a ∈ B

lemma mem_markedChoices {I E : Type} {S : Finset I} {f : I → E} {B : Set (Fin k → E)}
    {a : Fin k → I} :
    a ∈ markedChoices S f B ↔ ((∀ l, a l ∈ S) ∧ Function.Injective a) ∧ f ∘ a ∈ B := by
  rw [markedChoices,mem_filter,mem_choices]

def Paths.marked (D : Paths Ω) (r : ℕ) (B : Set (Fin k → Space)) (ω : Ω) :=
  markedChoices (range (D.data ω r).size) (D.atRow ω) B

lemma Paths.marked_sub (D : Paths Ω) (r : ℕ) (B : Set (Fin k → Space)) (ω : Ω) :
    D.marked r B ω ⊆ choices (range (D.data ω r).size) k :=
  filter_subset _ _

lemma Paths.marked_filter (D : Paths Ω) (r : ℕ) (S : Set Space)
    (B : Set (Fin k → Space)) (ω : Ω) :
    D.marked r (every k S ∩ B) ω =
      (choices (D.members r S ω) k).filter (fun a => D.atRow ω ∘ a ∈ B) := by
  rw [D.choices_filter]
  simp only [members,Set.mem_univ,filter_true,marked,markedChoices,filter_filter,
    Set.mem_inter_iff]

end Subthree.Frob.Prefix
