import Subthree.BandMatrices

/-! Taking the partial trace of a lifted sandwich inserts the original overlap entrywise. -/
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
lemma weighted_feature (μ : Weights W) (x : W → Vec I) (w : W) (i k : I) :
    Quad.features μ x x w (i,k) = analysis μ x w i * x w k () := by
  rw [Quad.feature_entry,analysis,rows,Matrix.of_apply,mul_assoc]

lemma partial_contraction (μ : Weights W) (x : W → Vec I) (R : W → W → ℝ) :
    partialTrace ((Quad.features μ x x)ᵀ * encode μ μ R * Quad.features μ x x) =
      (analysis μ x)ᵀ * encode μ μ (fun i j => kernel x i j * R i j) * analysis μ x := by
  ext a b
  simp only [partialTrace,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
    weighted_feature,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [encode,encode,Matrix.of_apply,Matrix.of_apply,kernel,entries,sum_mul,mul_sum,mul_sum,sum_mul]
  apply sum_congr rfl
  intro k _
  ring

omit [Fintype I] in
lemma partial_scale (M : Matrix (I × K) (I × K) ℝ) (a : ℝ) :
    partialTrace (a • M) = a • partialTrace M := by
  ext i j
  simp only [partialTrace,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]


end Residual

end Subthree.Frob
