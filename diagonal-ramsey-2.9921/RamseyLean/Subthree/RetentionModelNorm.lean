import Subthree.RetentionStandardMap

/-! Dimension-free estimates for projected two-slot tensors and their Gaussian moments. -/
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

lemma pair_tensor_sq (P : Matrix I I ℝ) :
    ‖pairTensor P‖^2 = ‖P‖^2 := by
  rw [squares,norm_square,← (Equiv.boolArrowEquivProd I).symm.sum_comp,
    Fintype.sum_prod_type,Finset.sum_comm]
  simp [pairTensor,Tensor.vec,Equiv.boolArrowEquivProd_symm_apply]

lemma diagonal_sq (P : Matrix I I ℝ) (Q : Matrix J J ℝ) :
    ‖diagonalMap P Q‖^2 = ‖P‖^2 + ‖Q‖^2 := by
  simp [norm_square,Fintype.sum_sum_type,diagonalMap]

open Wick
variable [DecidableEq A]

def gaussianSize (A : Type) [Fintype A] [DecidableEq A] (C : ℝ) :=
  (Fintype.card (Matching A):ℝ) * C ^ Fintype.card (Idx A)

lemma gaussian_norm (A : Type) [Fintype A] [DecidableEq A] {v : Vec (Bool → I)}
    (hv : ‖v‖ ≤ C) : ‖gaussian A v‖ ≤ gaussianSize A C := by
  unfold gaussian
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_sum (fun m _ => (copies_norm (enumeration m) v).le.trans
    (pow_le_pow_left₀ (norm_nonneg v) hv _)))
  rw [sum_const,card_univ,nsmul_eq_mul,gaussianSize]

end Subthree.Frob.Residual.Retain
