import Subthree.RecoveryCentered

/-! The two nontrivial covariance blocks are restrictions of standardized moment errors, with one correction for the mean. -/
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

def crossBlock (a : A) := (1/√2) •
  ((m:ℝ) • U.cubic a - (√(m:ℝ)) • (U.bias a * (Quad.vectorize (U.p a))ᵀ))

lemma gap_cross (a : A) (j : J) (s : I × I) :
    U.gap a (.inr (.inl j)) (.inr (.inr s)) = U.crossBlock a j s := by
  simp only [gap,Matrix.sub_apply,Quad.cov_entry,input_quad,input_lin,one_mul,
    featureModel,diagonalMap,fromBlocks_apply₂₂,fromBlocks_apply₁₂,Matrix.zero_apply,sub_zero,
    mean_cross,Real.sq_sqrt U.size.le,crossBlock,Matrix.smul_apply,smul_eq_mul,cubic_entry,
    Matrix.mul_apply,Fintype.sum_unique,show (default : Unit) = () from rfl,bias_entry,transpose_apply,Quad.vectorize,
    Tensor.vec,Matrix.of_apply]
  ring

lemma gap_quartic (a : A) (s t : I × I) :
    U.gap a (.inr (.inr s)) (.inr (.inr t)) = (m:ℝ)/2 * U.quartic a s t := by
  simp only [gap,Matrix.sub_apply,Quad.cov_entry,input_quad,one_mul,featureModel,
    diagonalMap,fromBlocks_apply₂₂,quartic_entry]
  rw [mean_centered (Real.sqrt_pos.mpr U.size) (U.u_pair a s.1 s.2) (U.u_pair a t.1 t.2),
    Real.sq_sqrt U.size.le]
  have hn := U.size
  field_simp
  ring

end Coordinates

end Subthree.Frob.Residual.Retain
