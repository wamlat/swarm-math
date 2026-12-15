import Subthree.LoebPairsCount

/-! Each slot other than the root contributes exactly one pair. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {J Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {H : J → Ω → ℝ}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma doubles_card (a : A) : (doubles a).card = Fintype.card A - 1 := by
  have he : (univ.erase a).image (twoSlots a) = doubles a := by
    ext q
    constructor
    · intro h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      exact two_mem (mem_erase.mp hb).1
    intro hq
    exact mem_image.mpr (doubles_form hq)
  rw [← he,card_image_of_injOn,card_erase_of_mem (mem_univ _),card_univ]
  intro b hb c _ hbc
  have h : twoSlots a c b := hbc ▸ (show twoSlots a b b from Or.inr rfl)
  exact h.resolve_left (mem_erase.mp hb).1

end Subthree.Frob.Loeb
