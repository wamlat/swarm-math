import Subthree.RecoveryGapHigh

/-! Add the three diagonal and three off-diagonal block energies of a symmetric matrix. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}
open Localize (whitening retained white_covariance whitening_op Isotropic multiplier)

lemma split_symmetric {M : Matrix (I ⊕ J) (I ⊕ J) ℝ} (h : Mᵀ = M) :
    ‖M‖^2 = ‖M.submatrix Sum.inl Sum.inl‖^2 +
      2 * ‖M.submatrix Sum.inr Sum.inl‖^2 + ‖M.submatrix Sum.inr Sum.inr‖^2 := by
  have he : (M.submatrix Sum.inl Sum.inr)ᵀ = M.submatrix Sum.inr Sum.inl :=
    congrArg (fun N => N.submatrix Sum.inr Sum.inl) h
  have hn := Matrix.frobenius_norm_transpose (M.submatrix Sum.inl Sum.inr)
  rw [he] at hn
  have he' := congrArg (fun r : ℝ => r^2) hn
  simp only [norm_square,Fintype.sum_sum_type,Matrix.submatrix_apply,sum_add_distrib] at he' ⊢
  linarith

lemma split_rows (M : Matrix (I ⊕ J) K ℝ) :
    ‖M‖^2 = ‖M.submatrix Sum.inl id‖^2 + ‖M.submatrix Sum.inr id‖^2 := by
  simp only [norm_square,Fintype.sum_sum_type,Matrix.submatrix_apply,id_eq]

end Subthree.Frob.Residual.Retain
