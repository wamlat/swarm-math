import Subthree.PartialOrder

/-! The partial trace of a family sandwich evaluates the coefficients as a matrix-valued quadratic form. -/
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

omit [Fintype I] in
lemma partial_sandwich (A : J → Matrix I K ℝ) (M : Matrix J J ℝ) :
    partialTrace (table A * M * (table A)ᵀ) =
      ∑ j, ∑ l, M j l • (A j * (A l)ᵀ) := by
  rw [Matrix.mul_assoc]
  ext i u
  simp only [partialTrace,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,table,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro k _
  ring

lemma partial_lift (A : J → Matrix I K ℝ) :
    partialTrace (liftFamily A * (liftFamily A)ᵀ) =
      partialTrace (table A * ((table A)ᵀ * table A) * (table A)ᵀ) := by
  rw [partial_sandwich,liftFamily,Matrix.transpose_sum,Matrix.sum_mul,partial_sum]
  apply sum_congr rfl
  intro j _
  rw [Matrix.mul_sum,partial_sum]
  apply sum_congr rfl
  intro l _
  rw [table_gram,Quad.kron_transpose]
  have he : Quad.kron (A j) (A j) * Quad.kron (A l)ᵀ (A l)ᵀ =
      Quad.kron (A j * (A l)ᵀ) (A j * (A l)ᵀ) :=
    (Matrix.mul_kronecker_mul _ _ _ _).symm
  rw [he,partial_kron,inner_trace']


end Residual

end Subthree.Frob
