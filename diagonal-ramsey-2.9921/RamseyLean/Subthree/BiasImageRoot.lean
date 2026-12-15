import Subthree.BiasFactorSlots

/-! For any choice of the distinguished slot the transformed cumulant sum satisfies the same recurrence. -/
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

lemma image_root (h : MomentLaw ν H) (a : A) :
    imageCum c j s ν H = rawMoment ν (combine c j H) s -
      ∑ p ∈ choices a, if p ≠ whole A then
        imageCum c j (subword s p) ν H * rawMoment ν (combine c j H) (remainder s p)
        else 0 := by
  rw [imageCum,combine_moment c j s h]
  simp_rw [fun v : A → B => proper_root h (j ∘ v) a,mul_sub,mul_sum]
  rw [sum_sub_distrib,sum_comm (s := univ) (t := choices a)]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ≠ whole A
  · simp only [proper,ite_eq_left hp]
    exact factor_slots c j s h p
  simp only [proper,ite_eq_right hp,mul_zero,sum_const_zero]

lemma image_expand (h : MomentLaw ν H) (a : A) :
    rawMoment ν (combine c j H) s = ∑ p ∈ choices a,
      imageCum c j (subword s p) ν H * rawMoment ν (combine c j H) (remainder s p) := by
  rw [combine_moment c j s h]
  simp_rw [fun v : A → B => h.expand (j ∘ v) a,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => factor_slots c j s h p

end Subthree.Frob.Loeb.Bias
