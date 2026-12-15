import Subthree.GroupPoisson

/-! Restricting a set of positions in a concatenation to each of its component lists. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {r : ℕ} {I : Fin r → Type} [∀ j, Fintype (I j)]
  {a : Fin r → ℕ} {b : Fin r → ℝ} {f : ∀ j, W → I j → ℝ}

def collectRows (f : ∀ j, W → I j → ℝ) (x : W) (t : Σ j, I j) := f t.1 x t.2

def sliceOf (S : Finset (Σ j, I j)) (j : Fin r) := univ.filter fun l => (⟨j,l⟩ : Σ j, I j) ∈ S

lemma slice_le (S : Finset (Σ j, I j)) (j : Fin r) : (sliceOf S j).card ≤ S.card := by
  apply card_le_card_of_injOn (Sigma.mk j)
  · exact fun _ h => (mem_filter.mp h).2
  intro l _ q _ h
  simpa using h

omit [Fintype W] in
lemma partial_collect (f : ∀ j, W → I j → ℝ) (x : W) (S : Finset (Σ j, I j)) :
    partialSum (collectRows f) S x =
      ∑ j, partialSum (f j) (sliceOf S j) x := by
  have he : univ.filter (· ∈ S) = S := by ext; simp
  rw [partialSum,← he,sum_filter,Fintype.sum_sigma,he]
  simp only [partialSum,collectRows,sliceOf,sum_filter]

end Subthree.Labels
