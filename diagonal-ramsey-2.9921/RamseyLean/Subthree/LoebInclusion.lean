import Subthree.LoebRing

/-! Equality and inclusion of internal events are detected on a set of indices in the ultrafilter. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable [∀ i, Nonempty (W i)]

lemma choose_point {R : ∀ i, W i → Prop} (h : ∀ᶠ i in U, ∃ w, R i w) :
    ∃ x : Point W, ∀ᶠ i in U, R i (x.val i) := by
  have ht (i) : ∃ w, (∃ v, R i v) → R i w := by
    by_cases hi : ∃ v, R i v
    · exact ⟨_,fun _ => hi.choose_spec⟩
    exact ⟨Classical.arbitrary _,fun hv => (hi hv).elim⟩
  choose w hw using ht
  exact ⟨⟨w⟩,h.mono fun i hi => hw i hi⟩

lemma lift_nonempty_iff : (lift E).Nonempty ↔ ∀ᶠ i in U, (E i).Nonempty :=
  ⟨lift_nonempty,fun h => choose_point (R := fun i w => w ∈ E i) h⟩

lemma lift_subset : lift E ⊆ lift F ↔ ∀ᶠ i in U, E i ⊆ F i := by
  constructor
  · intro h
    by_contra hn
    have ht : ∀ᶠ i in U, ¬E i ⊆ F i := Ultrafilter.eventually_not.mpr hn
    obtain ⟨x,hx⟩ := choose_point (R := fun i w => w ∈ E i ∧ w ∉ F i)
      (ht.mono fun _ hi => Set.not_subset.mp hi)
    exact (Ultrafilter.eventually_not.mp (hx.mono fun _ hi => hi.2))
      (h (show x ∈ lift E from hx.mono fun _ hi => hi.1))
  intro h x hx
  exact (h.and ((mem x E).mp hx)).mono fun _ hi => hi.1 hi.2

lemma lift_eq : lift E = lift F ↔ ∀ᶠ i in U, E i = F i := by
  simp only [Set.Subset.antisymm_iff,lift_subset,eventually_and]

lemma lift_disjoint : Disjoint (lift E) (lift F) ↔ ∀ᶠ i in U, Disjoint (E i) (F i) := by
  rw [Set.disjoint_iff_inter_eq_empty,← lift_inter,← lift_empty,lift_eq]
  simp only [Set.disjoint_iff_inter_eq_empty]

end Subthree.Frob.Loeb
