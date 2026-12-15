import Subthree.WordPairTags

/-! Pulling back the separation rule and then counting in the second copy gives the original number of permitted matches. -/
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
lemma twin_permitted (R S : Lists W L n) (a : ∀ i, I i → L i) (b : ∀ i, J i → L i)
    (p q : ∀ i, W i → I i → Prop) (G : ∀ i, L i → L i → Prop) :
    (fun i => permittedCount (pullPairs Bool (G i)) (tag a true i) (tag b false i)
        ((R.twins a p).f i) ((S.twins a q).f i)) =
      (fun i => permittedCount (G i) (a i) (b i) (R.f i) (S.f i)) := by
  funext i l x y
  apply sum_congr rfl
  intro r _
  simp [twins,copies,twin,tag,pullPairs]

lemma twin_projected (μ : ∀ i, Weights (W i)) (R S : Lists W L n)
    (a : ∀ i, I i → L i) (b : ∀ i, J i → L i)
    (p q : ∀ i, W i → I i → Prop) (P Q : Partition W n) :
    projectedPair μ (R.twins a p) (S.twins a q) (tag b false) P Q =
      projectedPair μ R S b P Q := by
  unfold projectedPair
  rw [second_tag,second_tag]

end Subthree.Frob.Lists
