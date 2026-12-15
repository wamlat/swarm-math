import Subthree.RegularTopModel

/-! Fold the independent second pivot into a single test of the first factor. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Pivot
open Retain
variable {H G : Type} [Fintype H] [Fintype G]
  {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix K W ℝ} {e : I × J ≃ L}

def lift (X : Matrix K W ℝ) (y : W → Vec J) : Matrix (K × J) W ℝ :=
  Matrix.of fun p w => X p.1 w * y w p.2 ()

lemma lift_norm (X : Matrix K W ℝ) (y : W → Vec J) (hy : ∀ w, ‖y w‖ ≤ B) :
    ‖lift X y‖^2 ≤ B^2*‖X‖^2 := by
  simp only [norm_square,Fintype.sum_prod_type,lift,Matrix.of_apply,mul_pow,mul_sum]
  apply sum_le_sum
  intro k _
  rw [sum_comm]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_sum,← squares,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hy w) 2) (sq_nonneg _)

lemma lift_op (hx : Op X 1) (hb : 0 ≤ B) (hy : ∀ w, ‖y w‖ ≤ B) :
    Op (lift X y) B := by
  apply Op.of_action hb
  intro v
  rw [Fintype.sum_prod_type,sum_comm]
  apply le_trans (b := ∑ j, (1:ℝ)^2*∑ w, (y w j () * v w)^2)
  swap
  · simp only [one_pow,one_mul,mul_pow]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun w _ => ?_
    rw [← sum_mul,← squares]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hy w) 2) (sq_nonneg _)
  refine sum_le_sum fun j _ => ?_
  simpa only [lift,Matrix.of_apply,mul_assoc] using hx.vector_sq (fun w => y w j ()*v w)

lemma lift_square (μ : Weights W) (e : I × J ≃ L) (X : Matrix K W ℝ)
    (x : W → Vec I) (y : W → Vec J) :
    ‖X * analysis μ (fun w => Tensor.box e (x w) (y w))‖^2 =
      ‖lift X y * analysis μ x‖^2 := by
  rw [norm_square,norm_square,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  rw [← e.sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply,analysis,rows,lift,Tensor.box,Tensor.vec,Matrix.of_apply,
    Equiv.symm_apply_apply]
  congr 1
  exact sum_congr rfl fun _ _ => by ring


end Pivot

end Residual

end Subthree.Frob
