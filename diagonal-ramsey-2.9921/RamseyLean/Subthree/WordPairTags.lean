import Subthree.WordPairCopies

/-! The two tagged classes recover the specified sublists and all entries of the second list. -/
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

omit [∀ i, DecidableEq (W i)] in
lemma first_tag (R : Lists W L n) (ha : ∀ i, Function.Injective (a i))
    (p : ∀ i, W i → I i → Prop) :
    (R.twins a p).reindexAt (tag a true) =
      fun i => takeRow (R.reindexAt a i) (p i) := by
  funext i x l
  have he : (∃ j, a i j = a i l ∧ p i x j) ↔ p i x l := by
    simp [(ha i).eq_iff]
  simp [twins,copies,twin,tag,reindexAt,takeRow,he]

omit [∀ i, DecidableEq (W i)] [∀ i, Fintype (J i)] in
lemma second_tag (R : Lists W L n) (a : ∀ i, I i → L i) (b : ∀ i, J i → L i)
    (p : ∀ i, W i → I i → Prop) :
    (R.twins a p).reindexAt (tag b false) = R.reindexAt b := by
  funext i x l
  simp [twins,copies,twin,tag,reindexAt]

omit [∀ i, DecidableEq (W i)] in
lemma Relation.twins {G : ∀ i, L i → L i → Prop} (hg : Relation R S G)
    (a : ∀ i, I i → L i) (p q : ∀ i, W i → I i → Prop) :
    Relation (R.twins a p) (S.twins a q) (fun i => pullPairs Bool (G i)) :=
  hg.pull (R.twin_le a p) (S.twin_le a q)

end Subthree.Frob.Lists
