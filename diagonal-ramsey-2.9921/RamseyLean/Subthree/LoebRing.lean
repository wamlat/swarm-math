import Subthree.LoebInternal

/-! The internal events form a ring generating the measurable space of sample sequences. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}

def ringOf (W : ℕ → Type) := Set.range (lift (W := W))

lemma internal (E : Event W) : lift E ∈ ringOf W := ⟨E,rfl⟩

lemma isRing (W : ℕ → Type) : IsSetRing (ringOf W) := by
  constructor
  · exact ⟨_,lift_empty⟩
  · rintro _ _ ⟨E,rfl⟩ ⟨F,rfl⟩
    exact ⟨_,lift_union E F⟩
  rintro _ _ ⟨E,rfl⟩ ⟨F,rfl⟩
  exact ⟨_,lift_diff E F⟩

instance space (W : ℕ → Type) : MeasurableSpace (Point W) :=
  MeasurableSpace.generateFrom (ringOf W)

lemma measurable_lift (E : Event W) : MeasurableSet (lift E) :=
  MeasurableSpace.measurableSet_generateFrom (internal E)

lemma lift_nonempty {E : Event W} (h : (lift E).Nonempty) :
    ∀ᶠ i in U, (E i).Nonempty := by
  obtain ⟨x,hx⟩ := h
  exact (mem x E |>.mp hx).mono fun _ hi => ⟨_,hi⟩

end Subthree.Frob.Loeb
