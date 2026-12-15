import Subthree.PrefixCoherence

/-! The total number of matches controls the whole ordered record on each finite prefix. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}

def boundedSet (r d : ℕ) : Finset (Snapshot r) :=
  univ.image fun t : Σ b : Fin (d+1), Fin b.val → Fin (r+1) → Fin (d+1) =>
    ⟨t.1.val,fun j k => (t.2 j k).val⟩

lemma bounded_mem {d : ℕ} {T : Snapshot r} (ht : T.size ≤ d)
    (h : ∀ j k, T.tags j k ≤ d) : T ∈ boundedSet r d := by
  exact mem_image.mpr ⟨⟨⟨_,Nat.lt_succ_of_le ht⟩,fun j k => ⟨_,Nat.lt_succ_of_le (h j k)⟩⟩,
    mem_univ _,rfl⟩

lemma snapshot_bound {d : ℕ} (ht : (active B r i w).card ≤ d) :
    snapshot B r i w ∈ boundedSet r d := by
  apply bounded_mem
  · exact le_trans (card_le_card (show roots B r i w ⊆ active B r i w from
      fun a ha => ((root_iff a).mp ha).1)) ht
  intro j k
  apply le_trans (card_filter_le _ _)
  apply le_trans _ ht
  apply card_le_card
  exact fun a ha => Lists.component_mem.mp ha |>.1

def history (B : Input μ n) (x : Point (Pair W)) : History :=
  fun r => fixedValue (snapshot B r) x

lemma history_meas (B : Input μ n) : Measurable (history B) :=
  Measurable.of_eval fun r => fixed_meas (snapshot B r)

end Subthree.Frob.Prefix
