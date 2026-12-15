import Subthree.WordPairSublists

/-! Selecting arbitrary sets of rows for each label preserves the list estimates and the moment bound for the total number of matches. -/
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

def takeLists (R : Lists W L n) (p : ∀ i, W i → L i → Prop) : Lists W L n where
  μ := R.μ
  f i := takeRow (R.f i) (p i)
  C := R.C
  k := R.k
  valid := R.valid.mono fun _ h => Padded.dominated h (takeRow_le h.nonneg _)

omit [∀ i, DecidableEq (W i)] in
lemma take_square (R S : Lists W L n) (h : S.μ = R.μ) (p q : ∀ i, W i → L i → Prop) :
    Square (draws R.μ) (fun i w =>
      matchesAt (takeRow (R.f i) (p i)) (takeRow (S.f i) (q i)) w.1 w.2) :=
  (R.takeLists p).count_square (S.takeLists q) h

omit [∀ i, DecidableEq (W i)] in
lemma distinct_symm (R S : Lists W L n) (i : ℕ) (x y : L i) :
    R.distinctGroups S i x y → R.distinctGroups S i y x := by
  unfold distinctGroups freePair link larger
  rw [peak_symm _ _ _ _ x y,eq_comm (a := x)]
  exact id

end Subthree.Frob.Lists
