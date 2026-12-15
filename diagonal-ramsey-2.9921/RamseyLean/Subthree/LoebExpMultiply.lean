import Subthree.LoebExpSum

/-! Multiplication of exponential sums and the corresponding product rule for a single rate insertion. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
variable {a b x y t : ℝ} {m n : ℕ}
variable (P Q : ExpSum)

def ExpSum.times : ExpSum where
  I := P.I × Q.I
  c i := P.c i.1 * Q.c i.2
  rate i := P.rate i.1 + Q.rate i.2
  nonneg i := add_nonneg (P.nonneg i.1) (Q.nonneg i.2)

lemma ExpSum.times_eval (x : ℝ) :
    (P.times Q).eval x = P.eval x * Q.eval x := by
  change (∑ i : P.I × Q.I, (P.c i.1 * Q.c i.2) *
    exp (-((P.rate i.1 + Q.rate i.2)*x))) = _
  rw [Fintype.sum_prod_type,eval,eval,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [add_mul,neg_add,exp_add]
  ring

lemma ExpSum.times_weight (x : ℝ) :
    (P.times Q).weight x = P.weight x * Q.eval x + P.eval x * Q.weight x := by
  change (∑ i : P.I × Q.I, (P.c i.1 * Q.c i.2) * (P.rate i.1 + Q.rate i.2) *
    exp (-((P.rate i.1 + Q.rate i.2)*x))) = _
  rw [Fintype.sum_prod_type,weight,eval,eval,weight,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [add_mul,neg_add,exp_add]
  ring

end Subthree.Frob.Loeb
