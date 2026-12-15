import Subthree.RecoveryFourth

/-! The reference operator on the symmetric square of the retained space. -/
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

def symSquare (P : Matrix I I ℝ) : Matrix (I × I) (I × I) ℝ :=
  Matrix.of fun a b => (P a.1 b.1 * P a.2 b.2 + P a.1 b.2 * P a.2 b.1)/2

omit [Fintype I] in
lemma square_symm (hp : Pᵀ = P) : (symSquare P)ᵀ = symSquare P := by
  have he (i j : I) : P i j = P j i := congrArg (fun M => M j i) hp
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [transpose_apply,symSquare,Matrix.of_apply]
  rw [he k i,he l j,he k j,he l i,mul_comm (P j k)]

lemma sym_square_vec {M : Matrix I I ℝ} (hs : Mᵀ = M) :
    symSquare P * Quad.vectorize M = Quad.vectorize (P * M * Pᵀ) := by
  ext ⟨i,j⟩
  simp only [symSquare,Quad.vectorize,Tensor.vec,Matrix.mul_apply,Matrix.of_apply,
    transpose_apply,Fintype.sum_prod_type,div_mul_eq_mul_div,add_mul,sum_add_distrib,
    ← Finset.sum_div,Finset.sum_mul]
  have he (k l : I) : M k l = M l k := congrArg (fun N => N l k) hs
  rw [sum_comm]
  conv_lhs =>
    arg 1
    arg 2
    enter [2,k,2,l]
    rw [he k l]
  simp only [mul_right_comm (P i _) (P j _)]
  ring

end Subthree.Frob.Residual.Retain
