import Subthree.LoebInclusion

/-! Countable saturation on the fixed graph ultrafilter. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable [∀ i, Nonempty (W i)]

theorem saturation (R : ℕ → Event W)
    (h : ∀ n : ℕ, ∃ x : Point W, ∀ m ∈ range n, x ∈ lift (R m)) :
    ∃ x : Point W, ∀ m, x ∈ lift (R m) := by
  let P := fun n i => ∃ w : W i, ∀ m ∈ range n, w ∈ R m i
  have ht (n) : ∀ᶠ i in U, P n i := by
    obtain ⟨x,hx⟩ := h n
    have hv := (eventually_all_finset (range n)
      (p := fun m i => x.val i ∈ R m i)).mpr hx
    exact hv.mono fun i hi => ⟨_,hi⟩
  obtain ⟨k,hk,_,hs⟩ := Ultra.select P ht
  obtain ⟨x,hx⟩ := choose_point (R := fun i w => ∀ m ∈ range (k i), w ∈ R m i) hs
  refine ⟨x,?_⟩
  intro m
  rw [mem]
  filter_upwards [hx,hk.eventually (eventually_gt_atTop m)] with i hi hm
  exact hi m (mem_range.mpr hm)

theorem descending (R : ℕ → Set (Point W)) (hr : ∀ n, R n ∈ ringOf W)
    (h : ∀ n : ℕ, ∃ x, ∀ m ∈ range n, x ∈ R m) : ∃ x, ∀ m, x ∈ R m := by
  choose E hE using hr
  simp_rw [← hE] at h ⊢
  exact saturation E h

end Subthree.Frob.Loeb
