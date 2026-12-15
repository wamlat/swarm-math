import Subthree.PrefixIndices

/-! Initial segments embed into longer prefixes and preserve the position indices exactly. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}

def extend (B : Input μ n) (h : r ≤ s) (i : ℕ) (a : Pos B r i) : Pos B s i :=
  ⟨Fin.castLE (Nat.succ_le_succ h) a.1,a.2⟩

lemma extend_index (h : r ≤ s) (a : Pos B r i) : index (extend B h i a) = index a := rfl

def embed (B : Input μ n) (h : r ≤ s) (i : ℕ) : Pos B r i ↪ Pos B s i where
  toFun := extend B h i
  inj' := fun _ _ he => index_inj B r i (congrArg (fun t : Pos B s i => index t) he)

lemma in_prefix (h : r ≤ s) (a : Pos B s i) :
    (∃ b, embed B h i b = a) ↔ a.1.val ≤ r := by
  constructor
  · rintro ⟨b,rfl⟩
    exact Nat.le_of_lt_succ b.1.isLt
  rintro he
  exact ⟨⟨⟨a.1.val,Nat.lt_succ_of_le he⟩,a.2⟩,rfl⟩

lemma index_early (h : r ≤ s) {a : Pos B s i} {b : Pos B r i}
    (he : index a ≤ index (embed B h i b)) : a.1.val ≤ r := by
  by_contra! hn
  exact he.not_gt (index_lt (lt_of_le_of_lt (Nat.le_of_lt_succ b.1.isLt) hn))

end Subthree.Frob.Prefix
