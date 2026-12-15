import Subthree.BiasCombination

/-! The sum over assignments of input variables factors over a chosen block and its complement. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Tensor.Rooted
variable {H : J → Ω → ℝ} [DecidableEq A] 
variable {L : Type} (c : L → B → ℝ) (j : B → J) (s : A → L)

def imageCum (ν : Measure Ω) (H : J → Ω → ℝ) :=
  ∑ v : A → B, coeffs c s v * cumulant ν H (j ∘ v)

omit [DecidableEq A] [Fintype B] in
lemma coeffs_split (v : A → B) (p : A → Prop) :
    coeffs c s v = coeffs c (subword s p) (subword v p) *
      coeffs c (remainder s p) (remainder v p) :=
  (Fintype.prod_subtype_mul_prod_subtype p (fun a => c (s a) (v a))).symm

lemma factor_slots (h : MomentLaw ν H) (p : A → Prop) :
    (∑ v : A → B, coeffs c s v *
      (cumulant ν H (subword (j ∘ v) p) * rawMoment ν H (remainder (j ∘ v) p))) =
    imageCum c j (subword s p) ν H * rawMoment ν (combine c j H) (remainder s p) := by
  rw [imageCum,combine_moment c j _ h,← assignment_sum p]
  apply sum_congr rfl
  intro v _
  rw [coeffs_split c s v p,mul_mul_mul_comm]
  rfl

end Subthree.Frob.Loeb.Bias
