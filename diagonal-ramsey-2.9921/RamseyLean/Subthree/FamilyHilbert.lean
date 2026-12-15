import Subthree.FamilyOperator

/-! The Frobenius norm of the lifted operator is exactly the norm of the coefficient Gram matrix. -/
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

lemma kron_inner (A B : Matrix I J ℝ) (C D : Matrix K L ℝ) :
    ⟪Quad.kron A C,Quad.kron B D⟫ = ⟪A,B⟫ * ⟪C,D⟫ := by
  simp only [inner_entries,Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  exact mul_mul_mul_comm _ _ _ _

lemma lift_norm_sq (A : J → Matrix I K ℝ) :
    ‖liftFamily A‖^2 = ‖(table A)ᵀ * table A‖^2 := by
  rw [← real_inner_self_eq_norm_sq,norm_square]
  simp only [liftFamily,sum_inner,inner_sum,kron_inner,table_gram,sq]
  rw [sum_comm]

lemma lift_norm (A : J → Matrix I K ℝ) : ‖liftFamily A‖ = ‖(table A)ᵀ * table A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (lift_norm_sq A)

omit [Fintype I] in
lemma lift_dyad (A : J → Matrix I K ℝ) (z : Vec K) :
    Quad.flatten (liftFamily A * box (Equiv.refl _) z z) = applyAll A z * (applyAll A z)ᵀ := by
  rw [family_action]
  have he : Quad.flatten (box (Equiv.refl _) z z) = z*zᵀ := box_flat _ _ _
  rw [he]
  have hu (j : J) : A j * (z*zᵀ) * (A j)ᵀ = (A j*z)*(A j*z)ᵀ := by
    rw [Matrix.transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ zᵀ]
  simp_rw [hu]
  ext i k
  simp [Matrix.sum_apply,Matrix.mul_apply,applyAll,mul_comm (z _ _) (A _ _ _)]


end Residual

end Subthree.Frob
