import Subthree.RunConditionalGaussian

/-! Two-point inequality for nonnegative increasing functions, including infinite values. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory Compare
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {f g : ℝ → ℝ≥0∞} {X Y : Ω → ℝ} {d : ℝ}

lemma ordered_product {a b c d : ℝ≥0∞} (hab : a ≤ b) (hcd : c ≤ d) :
    a*d + b*c ≤ a*c + b*d := by
  obtain ⟨u,rfl⟩ := exists_add_of_le hcd
  rw [mul_add,mul_add,add_assoc,add_comm (a*u)]
  exact add_le_add_right (add_le_add_right (mul_le_mul_left hab u) _) _

lemma monotone_pairs (hf : Monotone f) (hg : Monotone g) (x y : ℝ) :
    f x*g y + f y*g x ≤ f x*g x + f y*g y := by
  rcases le_total x y with h|h
  · exact ordered_product (hf h) (hg h)
  rw [add_comm,add_comm (f x*g x)]
  exact ordered_product (hf h) (hg h)

end Subthree.Frob.Loeb
