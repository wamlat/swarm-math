import Subthree.BalancedRoot

/-! Cauchy–Schwarz bounds the quadratic penalty using the prescribed marginals. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

def weighted (R X : Matrix W W ℝ) := Matrix.of fun i j => R i j*X i j

lemma Balanced.column_bound (h : Balanced μ R) (X : Matrix W W ℝ) (k j : W) :
    (R*weighted R X) k j ^2 ≤ μ.mass j * ∑ i, (R k i)^2 * X i j^2 := by
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun i => R i j) (fun i => R k i*X i j)
  rw [h.col] at hh
  simp only [mul_pow] at hh
  rw [Matrix.mul_apply]
  simp only [weighted,Matrix.of_apply,mul_left_comm (R k _) (R _ j)]
  exact hh

lemma Balanced.weighted_bound (h : Balanced μ R) (X : Matrix W W ℝ) :
    ‖R*weighted R X‖^2 ≤ ∑ i, ∑ j, μ.mass i*μ.mass j*X i j^2 := by
  rw [norm_square]
  apply (sum_le_sum fun k _ => sum_le_sum fun j _ => h.column_bound X k j).trans_eq
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum,sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,h.col]
  ring


end Coupling

end Subthree.Frob
