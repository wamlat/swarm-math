import Subthree.LikelihoodScalarNormal

/-! The even scalar moment times the pair-label and orientation factor is the factorial of the number of slots. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open MeasureTheory ProbabilityTheory Regular
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {n d k : ℕ}

theorem normal_factorial (k : ℕ) : 2^k * (Gamma (1/2+k)/Gamma (1/2)) *
    ((k.factorial:ℝ) * 2^k) = ((2*k).factorial:ℝ) := by
  induction k with
  | zero => simp; exact (Gamma_pos_of_pos (by positivity)).ne'
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc,Gamma_add_one (by positivity),
      show 2*(k+1) = (2*k+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    rw [← ih,pow_succ]
    ring

lemma normal_match [DecidableEq A] (h : Fintype.card A = 2*k) :
    (∫ x : ℝ, x^(Fintype.card A) ∂gaussianReal 0 1) =
      (Fintype.card (Wick.Matching A):ℝ) := by
  conv_lhs => rw [h,scalar_even]
  have he : (Fintype.card (Wick.Matching A):ℝ) * ((k.factorial:ℝ) * 2^k) =
      ((2*k).factorial:ℝ) := by exact_mod_cast Wick.card h
  exact mul_right_cancel₀ (by positivity : (k.factorial:ℝ)*2^k ≠ 0)
    ((normal_factorial k).trans he.symm)

end Subthree.Frob.Residual.Retain
