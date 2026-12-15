import Subthree.LoebFiniteTests

/-! Expand products of the finite exponential sums on their grid of rates. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}

abbrev GridPoint (P : J → ExpSum) := ∀ j, (P j).I

def massAt (P : J → ExpSum) (r : GridPoint P) := ∏ j, (P j).c (r j)

def rates (P : J → ExpSum) (r : GridPoint P) (j : J) := (P j).rate (r j)

omit [Fintype J] in
lemma rate_nonneg (P : J → ExpSum) (r : GridPoint P) : 0 ≤ rates P r :=
  fun j => (P j).nonneg (r j)

def decay (t z : J → ℝ) := exp (-(∑ j, t j * z j))

def rateProd (s : Finset J) (t : J → ℝ) := ∏ j ∈ s, t j

lemma decay_sum (t z w : J → ℝ) : decay t (z+w) = decay t z * decay t w := by
  simp only [decay,Pi.add_apply,mul_add,sum_add_distrib,neg_add,exp_add]

lemma grid_expansion (P : J → ExpSum) (z : J → ℝ) :
    (∏ j, (P j).eval (z j)) = ∑ r, massAt P r * decay (rates P r) z := by
  unfold ExpSum.eval
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [prod_mul_distrib,massAt,decay,← sum_neg_distrib,exp_sum]
  rfl

end Subthree.Frob.Loeb
