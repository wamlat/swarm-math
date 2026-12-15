import Subthree.RunWhitenedMoments

/-! A small projected Gram error recovers the rectangular array when it has a small support projection. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}

lemma projection_gram_loss {Q : Matrix I I ℝ} {P : Matrix J J ℝ}
    (hq : IsProj Q) (hs : X*P = X) :
    ‖Q*X‖^2 ≤ ‖P‖ * ‖(X*Xᵀ)*Q‖ := by
  have he : ‖Q*X‖^2 = ⟪(Q*X)ᵀ*(Q*X),P⟫ := by
    rw [move_left,Matrix.transpose_transpose,Matrix.mul_assoc,hs,
      real_inner_self_eq_norm_sq]
  rw [he,real_inner_comm]
  apply (inner_le _ _).trans
  rw [← gram_norm,Matrix.transpose_mul,hq.symm,Matrix.mul_assoc Q X,← Matrix.mul_assoc X]
  exact mul_le_mul_of_nonneg_left ((hq.bound _).trans_eq (one_mul _)) (norm_nonneg _)

end Subthree.Frob.Residual.Retain
