import Subthree.BiasImageRoot

/-! Multilinearity of the actual cumulant follows by induction on the number of slots. Finite linear images preserve the moment law. -/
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

theorem combine_cumulant (h : MomentLaw ν H) {A : Type} [Fintype A] [DecidableEq A]
    (s : A → L) : cumulant ν (combine c j H) s = imageCum c j s ν H := by
  by_cases ha : Nonempty A
  · rw [cumulant,dite_eq_left ha,image_root c j s h (Classical.choice ha)]
    congr 1
    apply sum_congr rfl
    intro p _
    by_cases hp : p ≠ whole A
    · rw [dite_eq_left hp,ite_eq_left hp,combine_cumulant h (subword s p)]
    rw [dite_eq_right hp,ite_eq_right hp]
  rw [cumulant,dite_eq_right ha,imageCum]
  symm
  exact sum_eq_zero fun v _ => by rw [cumulant,dite_eq_right ha,mul_zero]
termination_by Fintype.card A
decreasing_by exact card_block hp

theorem combine_law (h : MomentLaw ν H) : MomentLaw ν (combine c j H) where
  integrable := by
    intro A _ s
    exact combine_int c j s h
  expand s a := by
    rw [image_expand c j s h a]
    apply sum_congr rfl
    intro p _
    rw [combine_cumulant c j h]

end Subthree.Frob.Loeb.Bias
