import Subthree.RecoverySecond

/-! The constant, linear, and centered-square blocks of the feature covariance up to degree two. -/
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

lemma gap_symm (a : A) : (U.gap a)ᵀ = U.gap a := by
  rw [gap,transpose_sub,Quad.cov_symm,featureModel_symm (U.p_proj a) (U.q_proj a)]

lemma gap_const (a : A) (x t : Unit) : U.gap a (.inl x) (.inl t) = 0 := by
  simp [gap,featureModel,diagonalMap,Quad.cov_entry,input_const,Weights.mean_const]

lemma gap_bias (a : A) (j : J) (x : Unit) :
    U.gap a (.inr (.inl j)) (.inl x) = √(m:ℝ) * U.bias a j () := by
  simp only [gap,Matrix.sub_apply,Quad.cov_entry,input_lin,input_const,mul_one,one_mul,
    featureModel,diagonalMap,fromBlocks_apply₂₁,Matrix.zero_apply,sub_zero,bias_entry,
    Weights.mean_scale]

lemma gap_center (a : A) (s : I × I) (x : Unit) :
    U.gap a (.inr (.inr s)) (.inl x) = 0 := by
  simp only [gap,Matrix.sub_apply,Quad.cov_entry,input_quad,input_const,mul_one,one_mul,
    featureModel,diagonalMap,fromBlocks_apply₂₁,Matrix.zero_apply,
    Weights.mean_scale,Weights.mean_sub,Weights.mean_const,u_pair,
    mul_inv_cancel_left₀ (Real.sqrt_pos.mpr U.size).ne',sub_self,mul_zero]

lemma gap_linear (a : A) (j k : J) :
    U.gap a (.inr (.inl j)) (.inr (.inl k)) = 0 := by
  simp only [gap,Matrix.sub_apply,Quad.cov_entry,input_lin,one_mul,featureModel,
    diagonalMap,fromBlocks_apply₂₂,fromBlocks_apply₁₁,mul_mul_mul_comm (√(m:ℝ)) _ (√(m:ℝ)),
    Real.mul_self_sqrt U.size.le,Weights.mean_scale,v_pair,mul_inv_cancel_left₀ U.size.ne',sub_self]

end Coordinates

end Subthree.Frob.Residual.Retain
