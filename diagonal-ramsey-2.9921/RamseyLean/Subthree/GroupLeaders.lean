import Subthree.GroupCardinality

/-! Choose the first matched position of its neighbourhood under any fixed indexing of the positions. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n}
variable {i r : ℕ} {w : Loeb.Pair W i} {A J : Type}
  {z : ∀ i, L i ↪ ℕ} {tag : ∀ i, Finset (L i) → A}

def firstIn (z : ∀ i, L i ↪ ℕ) (i : ℕ) (l : L i) (T : Finset (L i)) :=
  ∀ q ∈ T, z i l ≤ z i q

def kind (z : ∀ i, L i ↪ ℕ) (tag : ∀ i, Finset (L i) → A)
    (a : A) (i : ℕ) (l : L i) (T : Finset (L i)) :=
  firstIn z i l T ∧ tag i T = a

def leaders (R S : Lists W L n) (z : ∀ i, L i ↪ ℕ) (i : ℕ) (w : Loeb.Pair W i) :=
  R.localSet S (firstIn z) i w

lemma mem_leaders (l : L i) :
    l ∈ R.leaders S z i w ↔ l ∈ R.found S i w ∧ firstIn z i l (R.component S i w l) :=
  mem_filter

lemma mem_kind (a : A) (l : L i) :
    l ∈ R.localSet S (kind z tag a) i w ↔
      l ∈ R.leaders S z i w ∧ tag i (R.component S i w l) = a := by
  rw [mem_leaders,localSet,mem_filter,kind,and_assoc]

lemma link_comm (R S : Lists W L n) (i : ℕ) (l q : L i) :
    link (R.larger S i) (pairLevel (n i)) l q ↔ link (R.larger S i) (pairLevel (n i)) q l := by
  rw [link,link,eq_comm,larger,peak_symm _ _ _ _ l q]

end Subthree.Frob.Lists
