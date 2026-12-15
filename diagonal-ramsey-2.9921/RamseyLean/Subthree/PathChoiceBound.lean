import Subthree.RunReadingLaw

/-! Ordering distinct labels keeps the number of tests bounded by a power of the number of available positions. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}

lemma choices_bound {I : Type} (S : Finset I) (k : ℕ) :
    (choices S k).card ≤ S.card^k := by
  apply (card_filter_le _ _).trans
  simp [Fintype.card_piFinset]

lemma choice_distance (t : ℕ) {a : Fin k → ℕ} (ha : a ∈ choices (range t) k)
    (f g : ℕ → ℝ) :
    |(∑ l, f (a l)) - ∑ l, g (a l)| ≤ ∑ l ∈ range t, |f l - g l| := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have he := mem_choices.mp ha
  rw [← sum_image (f := fun l => |f l - g l|) (g := a) he.2.injOn]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr (fun _ _ => he.1 _))
    (fun _ _ _ => abs_nonneg _)

end Subthree.Frob.Prefix
