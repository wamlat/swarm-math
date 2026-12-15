import Subthree.LoebLinearPower

/-! Summing over assignments of indices to slots factors over a block and its complement. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {J Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {H : J → Ω → ℝ}
  [Fintype A] [DecidableEq A] [Fintype B]
variable (c : B → ℝ) (j : B → J)

variable (q : A → Prop)

omit [DecidableEq A] [Fintype B] in
lemma coeff_split (s : A → B) :
    coeff c s = coeff c (subword s q) * coeff c (remainder s q) :=
  (Fintype.prod_subtype_mul_prod_subtype q (fun a => c (s a))).symm

lemma assignment_sum (f : (Subtype q → B) → ℝ) (g : ({a // ¬q a} → B) → ℝ) :
    (∑ s : A → B, f (subword s q) * g (remainder s q)) = (∑ u, f u) * (∑ v, g v) := by
  let e := Equiv.piEquivPiSubtypeProd q (fun _ => B)
  refine (e.sum_comp (fun t => f t.1 * g t.2)).trans ?_
  rw [Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]

theorem MomentLaw.split_sum (h : MomentLaw ν H) :
    (∑ s : A → B, coeff c s *
      (rawMoment ν H (subword (j ∘ s) q) * rawMoment ν H (remainder (j ∘ s) q))) =
      (∫ ω, linear c j H ω ^ Fintype.card (Subtype q) ∂ν) *
      (∫ ω, linear c j H ω ^ Fintype.card {a // ¬q a} ∂ν) := by
  rw [h.linear_moment c j (Subtype q),h.linear_moment c j {a // ¬q a},← assignment_sum]
  apply sum_congr rfl
  intro s _
  rw [coeff_split c q,mul_mul_mul_comm]
  rfl

end Subthree.Frob.Loeb
