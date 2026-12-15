import Subthree.LikelihoodParameterBox

/-! Bound positive powers in Frobenius norm and traces from the second power onwards. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {T : Matrix I I ℝ} {b : Vec J}

lemma frobenius_power (T : Matrix I I ℝ) (k : ℕ) : ‖T^(k+1)‖ ≤ ‖T‖^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ T (k+1),pow_succ ‖T‖ (k+1)]
    exact (op_of_frob _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg T))

lemma absolute_trace (T : Matrix I I ℝ) (k : ℕ) : |powerTrace T (k+1)| ≤ ‖T‖^(k+2) := by
  rw [powerTrace,pow_succ T (k+1),← Matrix.transpose_transpose (T^(k+1)),← inner_trace]
  apply (abs_real_inner_le_norm _ _).trans
  rw [Matrix.frobenius_norm_transpose,pow_succ ‖T‖ (k+1)]
  exact mul_le_mul_of_nonneg_right (frobenius_power T k) (norm_nonneg _)

lemma in_box (hb : ‖b‖ ≤ L) (ht : ‖T‖ ≤ L) :
    parameters (‖b‖^2) (powerTrace T) ∈ boxSet L := by
  intro i
  apply abs_le.mp
  cases i with
  | none =>
    rw [parameters,radius,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hb _
  | some k =>
    exact (absolute_trace T k).trans (pow_le_pow_left₀ (norm_nonneg _) ht _)

end Chaos

end Subthree.Frob.Residual.Retain
