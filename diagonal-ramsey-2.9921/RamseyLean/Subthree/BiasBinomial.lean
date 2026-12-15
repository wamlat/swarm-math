import Subthree.BiasPick

/-! Group the choices of the two subsets by their sizes and evaluate the binomial weights. -/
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

lemma by_size (r : ℕ) (f : ℕ → ℝ) :
    (∑ D : Finset (Fin r), f D.card) = ∑ j ∈ range (r+1), (r.choose j:ℝ) * f j := by
  rw [← powerset_univ,sum_powerset,card_univ,Fintype.card_fin]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ _ ∈ powersetCard j (univ : Finset (Fin r)), f j :=
      sum_congr rfl fun _ ht => congrArg f (mem_powersetCard.mp ht).2
    _ = _ := by rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma binomial_sum (M C : ℕ → ℕ → ℝ) (r n : ℕ) :
    (∑ D : Finset (Fin r), ∑ U : Finset (Fin n),
      C (r-D.card) U.card * M D.card (n-U.card)) =
      ∑ j ∈ range (r+1), (r.choose j:ℝ)*conv (C (r-j)) (M j) n := by
  rw [by_size r (fun j => ∑ U : Finset (Fin n), C (r-j) U.card * M j (n-U.card))]
  refine sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  rw [by_size n (fun k => C (r-j) k * M j (n-k))]
  simp only [conv,mul_assoc]

end Subthree.Frob.Loeb.Bias
