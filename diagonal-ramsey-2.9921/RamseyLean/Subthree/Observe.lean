import Subthree.DegreeLemma

/-! Finite observations. An observation is encoded by a map from the
row set to itself, so the class of possible refinements is finite.
Only equality of outputs matters. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Ent
open scoped Topology

namespace Observe
variable {W L B : Type} [Fintype W] [DecidableEq W] [Fintype L] [Fintype B]
  {μ : Weights W} {z w : W → W} {f g : W → ℝ}

def cells (z : W → W) := univ.image z

def Refines (w z : W → W) := ∀ i j, w i = w j → z i = z j

def Known (z : W → W) {E : Type} (F : W → E) := ∀ i j, z i = z j → F i = F j

omit [DecidableEq W] [Fintype W] in
lemma Refines.trans {u : W → W} (hw : Refines w z) (hu : Refines z u) : Refines w u :=
  fun i j h => hu i j (hw i j h)

omit [DecidableEq W] [Fintype W] in
lemma Known.finer {E : Type} {F : W → E} (hf : Known z F) (hw : Refines w z) : Known w F :=
  fun i j h => hf i j (hw i j h)

def join (z : W → W) (b : W → B) (i : W) : W :=
  Classical.choose (show ∃ j : W, (z j,b j) = (z i,b i) from ⟨i,rfl⟩)

omit [Fintype W] [DecidableEq W] [Fintype B] in
lemma join_spec (z : W → W) (b : W → B) (i : W) :
    (z (join z b i), b (join z b i)) = (z i,b i) :=
  Classical.choose_spec (show ∃ j : W, (z j,b j) = (z i,b i) from ⟨i,rfl⟩)

omit [Fintype W] [DecidableEq W] [Fintype B] in
lemma join_iff (z : W → W) (b : W → B) (i j : W) :
    join z b i = join z b j ↔ z i = z j ∧ b i = b j := by
  constructor
  · intro h
    have he := (join_spec z b i).symm.trans
      ((congrArg (fun v => (z v,b v)) h).trans (join_spec z b j))
    exact Prod.mk.inj he
  rintro ⟨hz,hb⟩
  unfold join
  simp only [hz,hb]

omit [Fintype W] [DecidableEq W] [Fintype B] in
lemma join_finer (z : W → W) (b : W → B) : Refines (join z b) z :=
  fun i j h => ((join_iff z b i j).mp h).1

omit [Fintype W] [DecidableEq W] [Fintype B] in
lemma join_known (z : W → W) (b : W → B) : Known (join z b) b :=
  fun i j h => ((join_iff z b i j).mp h).2

lemma join_size (z : W → W) (b : W → B) :
    (cells (join z b)).card ≤ (cells z).card * Fintype.card B := by
  classical
  let D := cells z ×ˢ (univ : Finset B)
  have hi : Set.InjOn (fun v : W => (z v,b v)) ↑(cells (join z b)) := by
    intro i hi j hj h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hj
    rw [join_iff]
    exact Prod.mk.inj ((join_spec z b i).symm.trans (h.trans (join_spec z b j)))
  have hs : (cells (join z b)).image (fun v => (z v,b v)) ⊆ D := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_univ _⟩
  have h := card_le_card hs
  rw [card_image_of_injOn hi,show D = cells z ×ˢ (univ : Finset B) from rfl,card_product,card_univ] at h
  exact h

lemma cells_pos (μ : Weights W) (z : W → W) : 0 < ((cells z).card:ℝ) := by
  obtain ⟨i,_hi⟩ : ∃ i, 0 < μ.mass i := by
    by_contra! hn
    have h := sum_nonpos (s := univ) fun i _ => hn i
    rw [μ.total] at h
    norm_num at h
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨z i,mem_image_of_mem _ (mem_univ i)⟩)

end Observe
end Subthree
