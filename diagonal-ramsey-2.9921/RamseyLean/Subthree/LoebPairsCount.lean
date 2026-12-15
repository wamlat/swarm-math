import Subthree.LoebLinearSplit

/-! Counting the two-element blocks through the chosen root. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {J Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {H : J → Ω → ℝ}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def doubles (a : A) := (choices a).filter fun q => Fintype.card (Subtype q) = 2

def twoSlots (a b : A) (x : A) := x = a ∨ x = b

lemma two_mem {a b : A} (h : b ≠ a) : twoSlots a b ∈ doubles a := by
  have he : univ.filter (twoSlots a b) = {a,b} := by ext x; simp [twoSlots]
  apply mem_filter.mpr
  refine ⟨by simp [choices,twoSlots],?_⟩
  rw [Fintype.card_subtype,he]
  simp [h.symm]

lemma doubles_form {a : A} {q : A → Prop} (hq : q ∈ doubles a) :
    ∃ b ∈ univ.erase a, twoSlots a b = q := by
  obtain ⟨ha,hc⟩ := mem_filter.mp hq
  have hx : a ∈ univ.filter q := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
  rw [Fintype.card_subtype] at hc
  obtain ⟨b,c,hbc,he⟩ := card_eq_two.mp hc
  have hq' (x : A) : q x ↔ x = b ∨ x = c := by
    have hr := congrArg (fun s : Finset A => x ∈ s) he
    simpa using (Iff.of_eq hr)
  rw [he,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨c,mem_erase.mpr ⟨hbc.symm,mem_univ _⟩,funext fun x => propext (hq' x).symm⟩
  exact ⟨b,mem_erase.mpr ⟨hbc,mem_univ _⟩,
    funext fun x => propext (or_comm.trans (hq' x).symm)⟩

end Subthree.Frob.Loeb
