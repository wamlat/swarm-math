import Subthree.GroupFactor

/-! For disjoint classes whose different members are mutually admissible, choices are independent injections within the classes. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}
variable {s : Fin d → A} {T : A → Finset L} {G : L → L → Prop}

structure Classes (G : L → L → Prop) (T : A → Finset L) : Prop where
  separate : ∀ a b, ∀ l ∈ T a, ∀ q ∈ T b, G l q ↔ l ≠ q
  unique : ∀ a b, ∀ l ∈ T a, l ∈ T b → a = b

abbrev Occurs (s : Fin d → A) (a : A) := { j : Fin d // s j = a }

abbrev Assign (s : Fin d → A) (T : A → Finset L) :=
  ∀ a, Occurs s a ↪ ↥(T a)

omit [Fintype L] [Fintype A] in
def assignVal (b : Assign s T) (j : Fin d) := (b (s j) ⟨j,rfl⟩).val

omit [Fintype L] [Fintype A] in
lemma assign_at (b : Assign s T) (a : A) (j : Occurs s a) :
    assignVal b j.val = (b a j).val := by
  rcases j with ⟨j,rfl⟩
  rfl

omit [Fintype A] in
lemma Classes.admits (h : Classes G T) (b : Assign s T) :
    assignVal b ∈ picks G (fun j => T (s j)) := by
  have ht (j) : assignVal b j ∈ T (s j) := (b (s j) ⟨j,rfl⟩).property
  refine (picks_mem ..).mpr ⟨ht,?_⟩
  intro i j hi
  apply (h.separate _ _ _ (ht i) _ (ht j)).mpr
  intro he
  have ha := h.unique _ _ _ (ht i) (he.symm ▸ ht j)
  have hb := (assign_at b (s i) ⟨j,ha.symm⟩)
  apply hi
  exact congrArg Subtype.val ((b (s i)).injective (Subtype.ext (he.trans hb)))

end Subthree.Labels
