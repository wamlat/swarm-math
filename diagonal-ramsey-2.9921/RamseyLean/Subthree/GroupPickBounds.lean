import Subthree.GroupPicks

/-! All orders of the stage counts share the same dominating power of the original total. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

omit [Fintype L] in
lemma picks_le (G : A → A → Prop) (T : Fin d → Finset A) (S : Finset L) (f : A → L)
    (hf : ∀ j, Set.InjOn f ↑(T j)) (hs : ∀ j, ∀ x ∈ T j, f x ∈ S) :
    (picks G T).card ≤ S.card ^ d := by
  let g : ↥(picks G T) → Fin d → ↥S := fun a j =>
    ⟨f (a.val j),hs j _ (((picks_mem ..).mp a.property).1 j)⟩
  have hi : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    funext j
    exact hf j (((picks_mem ..).mp a.property).1 j) (((picks_mem ..).mp b.property).1 j)
      (congrArg Subtype.val (congrFun h j))
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective g hi

lemma picks_project (G : L → L → Prop) (B : Fin d → Finset (L × A)) (T : Fin d → Finset L)
    (c : L → A) (hc : ∀ j, ∀ t : L × A, t ∈ B j ↔ t.1 ∈ T j ∧ t.2 = c t.1) :
    (picks (pullPairs A G) B).card = (picks G T).card := by
  apply card_bij (fun a _ j => (a j).1)
  · intro a ha
    obtain ⟨hm,hf⟩ := (picks_mem ..).mp ha
    exact (picks_mem ..).mpr ⟨fun j => ((hc j _).mp (hm j)).1,hf⟩
  · intro a ha b hb h
    funext j
    have he : (a j).1 = (b j).1 := congrFun h j
    apply Prod.ext he
    rw [((hc j _).mp (((picks_mem ..).mp ha).1 j)).2,
      ((hc j _).mp (((picks_mem ..).mp hb).1 j)).2,he]
  intro b hb
  obtain ⟨hm,hf⟩ := (picks_mem ..).mp hb
  exact ⟨fun j => (b j,c (b j)),(picks_mem ..).mpr
    ⟨fun j => (hc j _).mpr ⟨hm j,rfl⟩,hf⟩,rfl⟩

end Subthree.Labels
