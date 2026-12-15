import Subthree.RecoveryBlockSum

/-! The squared discrepancy is the sum of the squared bias, mixed block and fourth order block with their multiplicities. -/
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
variable [DecidableEq W] [DecidableEq I] [DecidableEq J]
variable {m k l : ℕ} {D : Split μ A}
namespace Coordinates
variable (U : Coordinates D y z m δ)

lemma gap_energy (a : A) :
    ‖U.gap a‖^2 = 2 * (m:ℝ) * ‖U.bias a‖^2 + 2 * ‖U.crossBlock a‖^2 +
      ((m:ℝ) / 2)^2 * ‖U.quartic a‖^2 := by
  have hm : ((U.gap a).submatrix Sum.inr Sum.inr)ᵀ =
      (U.gap a).submatrix Sum.inr Sum.inr :=
    congrArg (fun N => N.submatrix Sum.inr Sum.inr) (U.gap_symm a)
  have hc : (((U.gap a).submatrix Sum.inr Sum.inr).submatrix Sum.inr Sum.inl) =
      (U.crossBlock a)ᵀ := by
    ext s j
    exact (congrArg (fun N => N (.inr (.inl j)) (.inr (.inr s))) (U.gap_symm a)).trans
      (U.gap_cross a j s)
  have hl : (((U.gap a).submatrix Sum.inr Sum.inl).submatrix Sum.inl id) =
      √(m:ℝ) • U.bias a := by
    ext j x
    exact U.gap_bias a j x
  have hq : (((U.gap a).submatrix Sum.inr Sum.inr).submatrix Sum.inr Sum.inr) =
      ((m:ℝ) / 2) • U.quartic a := by
    ext s t
    exact U.gap_quartic a s t
  rw [split_symmetric (U.gap_symm a),split_symmetric hm,split_rows,hc,hl,hq,
    Matrix.frobenius_norm_transpose,norm_smul,norm_smul,mul_pow,mul_pow,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,Real.sq_sqrt U.size.le]
  simp [norm_square,gap_const,gap_linear,gap_center]
  ring

end Coordinates

end Subthree.Frob.Residual.Retain
