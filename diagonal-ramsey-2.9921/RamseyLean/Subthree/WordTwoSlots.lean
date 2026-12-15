import Subthree.RunRootLoss

/-! Two distinct slots, each restricted to the range of a label map. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L I J : Type} [Fintype W] [Fintype L] [Fintype I] [Fintype J]
  {μ : Weights W} {u v : W → L → ℝ} {G : L → L → Prop}
  {a : I → L} {b : J → L}

def twoSets (a : I → L) (b : J → L) (t : Fin 2) :=
  if t = 0 then Set.range a else Set.range b

omit [Fintype I] [Fintype J] in
lemma choices_two (hg : ∀ l r, G l r → G r l) (a : I → L) (b : J → L) (w : Fin 2 → L) :
    w ∈ choices G (twoSets a b) ↔
      (w 0 ∈ Set.range a ∧ w 1 ∈ Set.range b) ∧ G (w 0) (w 1) := by
  simp only [choices,mem_inter,selected,mem_filter,mem_univ,true_and,allowed]
  have ht : (∀ t, w t ∈ twoSets a b t) ↔ w 0 ∈ Set.range a ∧ w 1 ∈ Set.range b := by
    simp [Fin.forall_fin_two,twoSets]
  rw [ht]
  apply and_congr_right
  intro _
  exact ⟨fun h => h 0 1 (by decide),by
    intro h i j hn
    fin_cases i <;> fin_cases j
    · exact (hn rfl).elim
    · exact h
    · exact hg _ _ h
    · exact (hn rfl).elim⟩

end Subthree.Labels
