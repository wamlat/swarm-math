import Subthree.WordPairAllowed

/-! Uniformity for sublists in the first slot via two tagged copies with the original separation rule. -/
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

theorem Relation.pair_sublists (hg : Relation R S G) (hn : Tendsto n U atTop)
    (h : S.μ = R.μ) (hs : ∀ i l r, G i l r → G i r l)
    (ha : ∀ i, Function.Injective (a i)) (hb : ∀ i, Function.Injective (b i))
    (p q : ∀ i, W i → I i → Prop) (T : Partition W n) :
    ∃ P Q : Partition W n, P.Finer T ∧ Q.Finer T ∧
      PairTest R.μ (fun i => takeRow (R.reindexAt a i) (p i))
        (fun i => takeRow (S.reindexAt a i) (q i))
        (fun i => permittedCount (G i) (a i) (b i) (R.f i) (S.f i))
        (projectedPair R.μ R S b P Q) := by
  obtain ⟨P,Q,hp,hq,he⟩ := (hg.twins a p q).pair_finer hn h
    (fun i l r => hs i l.1 r.1) (tag_inj ha true) (tag_inj hb false) T
  rw [first_tag R ha,first_tag S ha,twin_permitted,twin_projected] at he
  exact ⟨P,Q,hp,hq,he⟩

end Subthree.Frob.Lists
