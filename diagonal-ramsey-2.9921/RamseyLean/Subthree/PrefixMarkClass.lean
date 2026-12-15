import Subthree.WordSublistSquare

/-! A profile coordinate counts precisely the matches in its own list linked to the specified position. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}

def coordinate (B : Input μ n) (j : Fin (r+1)) (i : ℕ) (l : (B j.val).L i) :
    Pos B r i := ⟨j,l⟩

lemma coordinate_inj (B : Input μ n) (j : Fin (r+1)) (i : ℕ) :
    Function.Injective (coordinate B j i) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

def adjacent (B : Input μ n) (j : Fin (r+1)) (i : ℕ) (a : Pos B r i) :
    Set ((B j.val).L i) :=
  {l | link ((lists B r true).larger (lists B r false) i)
    (pairLevel (n i)) a (coordinate B j i l)}

lemma profile_class (B : Input μ n) (j : Fin (r+1)) (i : ℕ) (w : Pair W i) (a : Pos B r i) :
    profile B r i w a j = (withinClass (((B j.val).rows true).f i)
      (((B j.val).rows false).f i) (adjacent B j i a) w).card := by
  have he (l : (B j.val).L i) : coordinate B j i l ∈ around B r i w a ↔
      l ∈ withinClass (((B j.val).rows true).f i)
        (((B j.val).rows false).f i) (adjacent B j i a) w := by
    rw [around,Lists.component_mem,Lists.found,mem_matchSet,withinClass,mem_filter,mem_matchSet]
    rfl
  symm
  apply card_bij (fun l _ => coordinate B j i l)
  · exact fun _ hl => mem_filter.mpr ⟨(he _).mpr hl,rfl⟩
  · exact fun _ _ _ _ h => coordinate_inj B j i h
  rintro ⟨k,l⟩ hl
  obtain ⟨ht,hk⟩ := mem_filter.mp hl
  change k = j at hk
  subst k
  exact ⟨l,(he _).mp ht,rfl⟩

end Subthree.Frob.Prefix
