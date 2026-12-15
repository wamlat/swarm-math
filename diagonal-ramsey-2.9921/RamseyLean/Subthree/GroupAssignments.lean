import Subthree.GroupSlots

/-! Each admissible selection determines its within-class injections uniquely. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}
variable {s : Fin d → A} {T : A → Finset L} {G : L → L → Prop}

omit [Fintype A] in
def Classes.assign (h : Classes G T) (s : Fin d → A) (b : Fin d → L)
    (hb : b ∈ picks G (fun j => T (s j))) : Assign s T := by
  have hm := (picks_mem ..).mp hb
  have he (a : A) (j : Occurs s a) : b j.val ∈ T a := by
    rcases j with ⟨j,rfl⟩
    exact hm.1 _
  exact fun a => ⟨fun j => ⟨b j.val,he a j⟩,by
    intro i j hij
    apply Subtype.ext
    by_contra ht
    exact (h.separate _ _ _ (hm.1 i.val) _ (hm.1 j.val)).mp
      (hm.2 i.val j.val ht) (congrArg Subtype.val hij)⟩

omit [Fintype L] [Fintype A] in
lemma assign_injective (s : Fin d → A) (T : A → Finset L) :
    Function.Injective (assignVal (s := s) (T := T)) := by
  intro b c he
  funext a
  apply Function.Embedding.ext
  intro i
  apply Subtype.ext
  rw [← assign_at,← assign_at,he]

omit [Fintype A] in
lemma Classes.equiv (h : Classes G T) (s : Fin d → A) :
    Nonempty (Assign s T ≃ ↥(picks G (fun j => T (s j)))) := by
  refine ⟨⟨fun b => ⟨assignVal b,h.admits b⟩,fun a => h.assign s a.val a.property,?_,?_⟩⟩
  · intro b
    exact assign_injective s T rfl
  intro a
  exact Subtype.ext rfl

end Subthree.Labels
