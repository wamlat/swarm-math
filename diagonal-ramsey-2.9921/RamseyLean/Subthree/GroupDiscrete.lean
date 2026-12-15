import Subthree.GroupLaw

/-! Read a value in any countable set, using a fixed fallback value on sequences escaping every finite set. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable {D : Type} [Nonempty D] {s : ∀ i, W i → D}

def fixedValue (s : ∀ i, W i → D) (x : Point W) :=
  if h : ∃ a, ∀ᶠ i in U, s i (x.val i) = a then Classical.choose h else Classical.choice ‹Nonempty D›

lemma fixed_eq {x : Point W} {a : D} (h : ∀ᶠ i in U, s i (x.val i) = a) : fixedValue s x = a := by
  have he : ∃ a, ∀ᶠ i in U, s i (x.val i) = a := ⟨a,h⟩
  obtain ⟨_,hi,hj⟩ := (he.choose_spec.and h).exists
  rw [fixedValue,dite_eq_left he]
  exact hi.symm.trans hj

lemma fixed_finite {x : Point W} {T : Finset D} (h : ∀ᶠ i in U, s i (x.val i) ∈ T) :
    ∀ᶠ i in U, s i (x.val i) = fixedValue s x := by
  have he : ∀ᶠ i in U, ∃ a : ↥T, s i (x.val i) = a.val :=
    h.mono fun _ hi => ⟨⟨_,hi⟩,rfl⟩
  obtain ⟨a,ha⟩ := (Ultrafilter.eventually_exists_iff
    (P := fun (a : ↥T) i => s i (x.val i) = a.val)).mp he
  rwa [fixed_eq ha]

lemma fixed_preimage [Countable D] (s : ∀ i, W i → D) (T : Set D)
    (ht : Classical.choice ‹Nonempty D› ∉ T) : MeasurableSet (fixedValue s ⁻¹' T) := by
  have he : fixedValue s ⁻¹' T = ⋃ a : T, lift (fun i => {w | s i w = a.val}) := by
    ext x
    rw [Set.mem_iUnion,Set.mem_preimage]
    constructor
    · intro h
      unfold fixedValue at h
      split at h
      · rename_i he
        exact ⟨⟨_,h⟩,he.choose_spec⟩
      exact (ht h).elim
    rintro ⟨a,ha⟩
    rw [fixed_eq (show ∀ᶠ i in U, s i (x.val i) = a.val from ha)]
    exact a.property
  rw [he]
  exact MeasurableSet.iUnion fun _ => measurable_lift _

end Subthree.Frob.Loeb
