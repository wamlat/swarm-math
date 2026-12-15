import Subthree.WordPairTransfer

/-! Make two copies of each label. In the first copy only, restrict its occurrences to a chosen set of rows. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells Loeb
variable {S : Lists W L n} {G : ∀ i, L i → L i → Prop}
  {μ : ∀ i, Weights (W i)} [∀ i, DecidableEq (W i)]
  {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {a : ∀ i, I i → L i} {b : ∀ i, J i → L i}
variable [∀ i, DecidableEq (L i)] {p q : ∀ i, W i → I i → Prop}

def tag (a : ∀ i, I i → L i) (c : Bool) (i : ℕ) (l : I i) := (a i l,c)

omit [∀ i, Fintype (I i)] [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] in
lemma tag_inj (ha : ∀ i, Function.Injective (a i)) (c : Bool) (i : ℕ) :
    Function.Injective (tag a c i) :=
  fun _ _ h => ha i (congrArg Prod.fst h)

def twin (R : Lists W L n) (a : ∀ i, I i → L i) (p : ∀ i, W i → I i → Prop)
    (i : ℕ) (x : W i) (z : L i × Bool) :=
  if z.2 = true ∧ ¬∃ l, a i l = z.1 ∧ p i x l then 0 else R.f i x z.1

omit [∀ i, DecidableEq (W i)] in
lemma twin_le (R : Lists W L n) (a : ∀ i, I i → L i) (p : ∀ i, W i → I i → Prop) :
    ∀ᶠ i in U, ∀ x z, 0 ≤ R.twin a p i x z ∧ R.twin a p i x z ≤ R.f i x z.1 := by
  filter_upwards [R.valid] with i hi
  intro x z
  unfold twin
  split <;> simp [hi.nonneg]

def twins (R : Lists W L n) (a : ∀ i, I i → L i) (p : ∀ i, W i → I i → Prop) :=
  R.copies _ (R.twin_le a p)

end Subthree.Frob.Lists
