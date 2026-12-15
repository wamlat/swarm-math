import Subthree.GroupPartition

/-! Sum over matched positions by groups and sum over groups by their marks. -/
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
variable {l q a : L i}

variable {E : Type} [AddCommMonoid E]

lemma component_sum (he : Clustered (R.larger S i) (n i) r (R.found S i w))
    (z : ∀ i, L i ↪ ℕ) (f : L i → E) :
    ∑ a ∈ R.found S i w, f a =
      ∑ l ∈ R.leaders S z i w, ∑ a ∈ R.component S i w l, f a := by
  rw [← leaders_cover he z,sum_biUnion (leaders_disjoint he z)]

lemma mark_sum (R S : Lists W L n) (z : ∀ i, L i ↪ ℕ) (tag : ∀ i, Finset (L i) → A)
    (i : ℕ) (w : Loeb.Pair W i) {T : Finset A}
    (ht : ∀ l ∈ R.leaders S z i w, tag i (R.component S i w l) ∈ T) (f : A → E) :
    ∑ l ∈ R.leaders S z i w, f (tag i (R.component S i w l)) =
      ∑ a ∈ T, R.multiplicity S z tag a i w • f a := by
  let g := fun l => tag i (R.component S i w l)
  rw [← sum_fiberwise_of_maps_to (g := g) ht]
  apply sum_congr rfl
  intro a _
  have he : (R.leaders S z i w).filter (fun l => g l = a) =
      R.localSet S (kind z tag a) i w := by
    ext l
    rw [mem_filter,mem_kind]
  rw [multiplicity,← he,← sum_const]
  exact sum_congr rfl fun _ hl => congrArg f (mem_filter.mp hl).2

end Subthree.Frob.Lists
