import Subthree.RecoverySymmetric

/-! The mixed featureModel fixes every feature from the retained coordinates. -/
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

def featureModel (P : Matrix I I ℝ) (Q : Matrix J J ℝ) :=
  diagonalMap (1 : Matrix Unit Unit ℝ) (diagonalMap Q (symSquare P))

lemma featureModel_symm (hp : IsProj P) (hq : IsProj Q) :
    (featureModel P Q)ᵀ = featureModel P Q := by
  simp only [featureModel,diagonalMap,Matrix.fromBlocks_transpose,transpose_one,
    transpose_zero,hq.symm,square_symm hp.symm]

lemma square_fixes {u : Vec I} (hu : P*u = u) :
    symSquare P * Quad.lifted u = Quad.lifted u := by
  rw [Quad.lifted,sym_square_vec (by simp),← Matrix.mul_assoc,hu,Matrix.mul_assoc,
    ← transpose_mul,hu]

lemma featureModel_fixes (hp : IsProj P) {u : Vec I} {v : Vec J}
    (hu : P*u = u) (hv : Q*v = v) :
    featureModel P Q * feature n P u v = feature n P u v := by
  rw [featureModel,feature,diagonal_vec,diagonal_vec,Matrix.one_mul,Matrix.mul_smul,hv,
    Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_smul,square_fixes hu,
    sym_square_vec hp.symm,hp.symm,hp.square,hp.square]

end Subthree.Frob.Residual.Retain
