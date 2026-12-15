import Subthree.LoebSaturation

/-! A countable covering of an internal event by internal events has a finite subcover. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable [∀ i, Nonempty (W i)]

theorem finite_cover {S : Set (Point W)} (hs : S ∈ ringOf W)
    {f : ℕ → Set (Point W)} (hf : ∀ n, f n ∈ ringOf W) (hc : S ⊆ ⋃ n, f n) :
    ∃ n, S ⊆ ⋃ m ∈ range n, f m := by
  by_contra! hn
  have hh (n : ℕ) : ∃ x, ∀ m ∈ range n, x ∈ S \ f m := by
    obtain ⟨x,hx,hv⟩ := Set.not_subset.mp (hn n)
    exact ⟨x,fun m hm => ⟨hx,fun ht => hv (Set.mem_iUnion₂.mpr ⟨m,hm,ht⟩)⟩⟩
  obtain ⟨x,hx⟩ := descending (fun n => S \ f n)
    (fun n => (isRing W).sdiff_mem hs (hf n)) hh
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hc (hx 0).1)
  exact (hx n).2 hn

theorem countable_bound (m : AddContent ℝ≥0∞ (ringOf W)) : m.IsSigmaSubadditive := by
  intro f hf hu
  obtain ⟨n,hn⟩ := finite_cover hu hf Set.Subset.rfl
  have he : (⋃ k, f k) = ⋃ k ∈ range n, f k :=
    Set.Subset.antisymm hn (Set.iUnion₂_subset fun k _ => Set.subset_iUnion f k)
  rw [he]
  exact (addContent_biUnion_le (isRing W) (fun k _ => hf k)).trans (ENNReal.sum_le_tsum _)

end Subthree.Frob.Loeb
