import Subthree.LoebShortBlocks

/-! The moment expansion reduces to summing over two-slot blocks containing the root. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {J Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {H : J → Ω → ℝ}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma pair_cumulant (h : GaussianMoments ν H) (s : A → J) (hA : Fintype.card A = 2) :
    cumulant ν H s = rawMoment ν H s := by
  have ha : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  rw [cumulant,dite_eq_left ha,sub_eq_self]
  apply sum_eq_zero
  intro q hq
  split
  · rename_i hn
    have hsmall := card_block hn
    have hx : Nonempty (Subtype q) := ⟨⟨_,(mem_filter.mp hq).2⟩⟩
    have hp := Fintype.card_pos (α := Subtype q)
    rw [single_cumulant h _ (by omega),zero_mul]
  rfl

theorem GaussianMoments.pairs (h : GaussianMoments ν H) (s : A → J) (a : A) :
    rawMoment ν H s =
      ∑ q ∈ (choices a).filter (fun q => Fintype.card (Subtype q) = 2),
      rawMoment ν H (subword s q) * rawMoment ν H (remainder s q) := by
  rw [h.expand s a,sum_filter]
  apply sum_congr rfl
  intro q hq
  have hx : Nonempty (Subtype q) := ⟨⟨a,(mem_filter.mp hq).2⟩⟩
  have hp := Fintype.card_pos (α := Subtype q)
  split
  · rename_i h₂
    rw [pair_cumulant h _ h₂]
  · by_cases he : Fintype.card (Subtype q) = 1
    · rw [single_cumulant h _ he,zero_mul]
    rw [h.higher _ (by omega),zero_mul]

end Subthree.Frob.Loeb
