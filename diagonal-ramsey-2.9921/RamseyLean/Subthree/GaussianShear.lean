import Subthree.UnitShape

/-! A triangular shear realizes the required block covariance with determinant one. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

def shear (B : Matrix I J ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  Matrix.fromBlocks 1 B 0 1

def tilt (B : Matrix I J ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  Matrix.fromBlocks (B*Bᵀ) B Bᵀ 0

lemma shear_product (B : Matrix I J ℝ) : shear B * (shear B)ᵀ = 1 + tilt B := by
  rw [shear,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,tilt,
    ← Matrix.fromBlocks_one,Matrix.fromBlocks_add]
  simp

lemma shear_det (B : Matrix I J ℝ) : (1 + tilt B).det = 1 := by
  rw [← shear_product,Matrix.det_mul,Matrix.det_transpose,shear,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_one]
  norm_num

omit [DecidableEq I] [DecidableEq J] in
lemma tilt_trace (B : Matrix I J ℝ) : (tilt B).trace = ‖B‖^2 := by
  rw [← gram_columns,Matrix.trace_mul_comm,Matrix.trace,Fintype.sum_sum_type]
  simp [tilt,Matrix.trace]

lemma shear_shape (B : Matrix I J ℝ) :
    ∃ S : Shape (I ⊕ J), S.mat = tilt B ∧ S.feeSum = ‖B‖^2/2 := by
  have hp : (1+tilt B).PosSemidef := by
    rw [← shear_product]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (shear B)
  simpa only [tilt_trace] using unit_shape hp (shear_det B)

end Normal
end Subthree.Ent
