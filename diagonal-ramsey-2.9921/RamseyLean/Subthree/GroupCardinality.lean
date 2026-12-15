import Subthree.GroupAssignments

/-! Different slots of a class must choose different representatives, giving a falling factorial for each class. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}
variable {s : Fin d → A} {T : A → Finset L} {G : L → L → Prop}

theorem Classes.count (h : Classes G T) (s : Fin d → A) :
    (picks G (fun j => T (s j))).card =
      ∏ a, (T a).card.descFactorial (Fintype.card (Occurs s a)) := by
  obtain ⟨e⟩ := h.equiv s
  rw [← Fintype.card_coe,← Fintype.card_congr e,Fintype.card_pi]
  exact prod_congr rfl fun a _ => by rw [Fintype.card_embedding_eq,Fintype.card_coe]

end Subthree.Labels
