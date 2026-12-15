import Subthree.GroupSeparated

/-! Ordered selections with specified marks count falling factorials of the multiplicities of those marks. -/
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

def multiplicity (R S : Lists W L n) (z : ∀ i, L i ↪ ℕ)
    (tag : ∀ i, Finset (L i) → A) (a : A) (i : ℕ) (w : Loeb.Pair W i) :=
  (R.localSet S (kind z tag a) i w).card

def groupCount (R S : Lists W L n) (z : ∀ i, L i ↪ ℕ)
    (tag : ∀ i, Finset (L i) → A) (a : A) (i : ℕ) (w : Loeb.Pair W i) : ℝ :=
  R.multiplicity S z tag a i w

variable [Fintype J]

def factorialProduct (s : Fin d → J) (b : J → ℕ) : ℝ :=
  ∏ j, ((b j).descFactorial (Fintype.card (Occurs s j)) : ℝ)

theorem selection_eq (R S : Lists W L n) (z : ∀ i, L i ↪ ℕ) (tag : ∀ i, Finset (L i) → A)
    {t : J → A} (ht : Function.Injective t) (s : Fin d → J) (i : ℕ) (w : Loeb.Pair W i) :
    R.localSelections S (fun j => kind z tag (t (s j))) i w =
      factorialProduct s (fun j => R.multiplicity S z tag (t j) i w) := by
  unfold localSelections factorialProduct multiplicity
  rw [(R.leader_classes S z tag i w ht).count s,Nat.cast_prod]

end Subthree.Frob.Lists
