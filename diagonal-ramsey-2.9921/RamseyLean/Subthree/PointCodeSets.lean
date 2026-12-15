import Subthree.PointRemoval

/-! Close a countable measurable generator under finite unions and differences in successive stages. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
open Ramsey
variable {M : Type} [MeasurableSpace M] {rate : ℝ}
  {t : Trial Ω M} {κ : Measure (Ω × M)} {ν : Measure M}
open MeasurableSpace
variable [CountablyGenerated M]

def stages (M : Type) [MeasurableSpace M] [CountablyGenerated M] : ℕ → Set (Set M)
  | 0 => insert ∅ (insert Set.univ (countableGeneratingSet M))
  | n+1 => stages M n ∪ Set.image2 (· ∪ ·) (stages M n) (stages M n) ∪
      Set.image2 (· \ ·) (stages M n) (stages M n)

lemma stages_increase : Monotone (stages M) := by
  apply monotone_nat_of_le_succ
  intro n A hA
  rw [stages]
  exact Or.inl (Or.inl hA)

lemma stages_count (n : ℕ) : (stages M n).Countable := by
  induction n with
  | zero =>
    rw [stages]
    exact (countable_countableGeneratingSet.insert _).insert _
  | succ n ih =>
    rw [stages]
    exact (ih.union (ih.image2 ih _)).union (ih.image2 ih _)

lemma stages_meas (n : ℕ) {A : Set M} (ha : A ∈ stages M n) : MeasurableSet A := by
  induction n generalizing A with
  | zero =>
    rw [stages] at ha
    rcases ha with rfl|rfl|ha
    · exact MeasurableSet.empty
    · exact MeasurableSet.univ
    exact measurableSet_countableGeneratingSet ha
  | succ n ih =>
    rw [stages] at ha
    rcases ha with (h|⟨B,hB,C,hC,rfl⟩)|⟨B,hB,C,hC,rfl⟩
    · exact ih h
    · exact (ih hB).union (ih hC)
    · exact (ih hB).diff (ih hC)

end Subthree.Frob.Prefix
