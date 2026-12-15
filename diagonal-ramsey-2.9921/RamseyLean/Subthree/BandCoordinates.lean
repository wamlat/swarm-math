import Subthree.SquareBand

/-! Exact covariance and mixed moments of the retained eigenvectors. -/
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

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)

lemma col_eq : (Quad.features μ x x)ᵀ * Quad.features μ x x =
    D.basis.q.mat D.basis.e := by simpa only [one_smul] using D.basis.col.symm

lemma mixed_eq :
    (Quad.features μ x x)ᵀ * analysis μ D.z = D.basis.q.Q * Matrix.diagonal D.value := by
  rw [D.transform,← Matrix.mul_assoc,D.col_eq,coeff,Axes.mat,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ D.basis.q.Qᵀ,D.basis.q.ortho.left,Matrix.mul_one,
    Matrix.mul_assoc,Matrix.diagonal_mul_diagonal]
  congr 2
  funext l
  exact mul_comm _ _

lemma diag_eq : (analysis μ D.z)ᵀ * analysis μ D.z = Matrix.diagonal D.value := by
  conv_lhs => lhs; rw [D.transform]
  rw [Matrix.transpose_mul,Matrix.mul_assoc,D.mixed_eq,coeff,Matrix.transpose_mul,
    Matrix.diagonal_transpose,Matrix.mul_assoc,D.basis.q.ortho.cancel,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext l
  rw [value,← mul_assoc,D.pick_sq]

lemma covariance : Quad.cov μ D.z (fun _ => 1) = Matrix.diagonal D.value := by
  rw [← analysis_right,D.diag_eq]

lemma score (l k : I × I) :
    μ.mean (fun w => D.z w l () * D.z w k ()) = if l = k then D.value l else 0 := by
  have hu := congrArg (fun A : Matrix (I × I) (I × I) ℝ => A l k) D.covariance
  simpa only [Quad.cov_entry,one_mul,Matrix.diagonal_apply] using hu

lemma mean_square : μ.mean (fun w => ‖D.z w‖^2) = ∑ l, D.value l := by
  rw [← analysis_norm,← gram_columns,D.diag_eq,Matrix.trace_diagonal]


end Band

end Residual

end Subthree.Frob
