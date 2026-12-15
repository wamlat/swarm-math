import Subthree.BiasWordMoment

/-! Count the two slot types in any selected part of a binary word. -/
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
variable {H : J → Ω → ℝ} [DecidableEq A] [DecidableEq B]
variable {s : A → Bool} {r n : ℕ}

variable {p : A → Prop} {D : Finset (Fin r)} {U : Finset (Fin n)}

omit [DecidableEq A] in
lemma mult_sum (s : A → Bool) (j : Bool) :
    mult s j = ∑ a, if s a = j then 1 else 0 := by
  rw [mult,Fintype.card_subtype,sum_boole,Nat.cast_id]

omit [DecidableEq A] in
lemma mult_sub (s : A → Bool) (p : A → Prop) (j : Bool) :
    mult (subword s p) j = ∑ a, if p a ∧ s a = j then 1 else 0 := by
  unfold mult subword
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun a => s a = j)),
    Fintype.card_subtype,sum_boole,Nat.cast_id]

lemma mult_true (r n : ℕ) : mult (tags r n) true = r := by
  rw [mult_sum,Fintype.sum_sum_type]
  simp [tags]

lemma mult_false (r n : ℕ) : mult (tags r n) false = n := by
  rw [mult_sum,Fintype.sum_sum_type]
  simp [tags]

end Subthree.Frob.Loeb.Bias
