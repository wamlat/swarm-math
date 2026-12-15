import Subthree.WordCompare

/-! Each test event is available in an accurate observation at the cost of a single bit. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells
open scoped Matrix.Norms.Frobenius
variable {S : Lists W L n} {G : ∀ i, L i → L i → Prop}
  [∀ i, DecidableEq (W i)] {P Q : Partition W n}

theorem observe_event [∀ i, DecidableEq (L i)] (R : Lists W L n) (E : Event W) :
    ∃ Z : Observation R, ∀ᶠ i in U, Known (Z.z i) (mark E i) := by
  let b (i) (x : W i) := decide (x ∈ E i)
  let r (i) := Observe.join (singleCell (W i)) (b i)
  have hh (i) : size (r i) ≤ log 2 := by
    simpa only [single_size,zero_add,Fintype.card_bool,Nat.cast_ofNat] using
      join_log (R.μ i) (singleCell (W i)) (b i)
  obtain ⟨Z,hz,_⟩ := R.observe r (Rates.Slow.constant _) (Eventually.of_forall hh)
  refine ⟨Z,?_⟩
  filter_upwards [Z.accurate] with i hi
  have he := hi.finer
  rw [hz] at he
  apply Known.finer _ he
  intro x y h
  have ht := join_known (singleCell (W i)) (b i) x y h
  simp only [b,decide_eq_decide] at ht
  simp only [mark,ht]

omit [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] in
lemma mark_abs (E : Event W) (i : ℕ) (x : W i) : |mark E i x| ≤ 1 :=
  (abs_of_nonneg (mark_nn E i x)).le.trans (mark_le E i x)

end Subthree.Frob.Lists
