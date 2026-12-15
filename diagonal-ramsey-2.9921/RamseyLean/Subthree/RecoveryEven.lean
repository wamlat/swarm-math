import Subthree.RecoveryOdd

/-! The Gaussian fourth moment on quadratic slots splits as the offset term and twice the symmetric square. -/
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

lemma model_quartic (a : A) (s t : I × I) :
    U.modelMoment Corners a (quads I J (s,t)) () =
      (m:ℝ)⁻¹ * (U.p a s.1 s.2 * U.p a t.1 t.2 + 2 * symSquare (U.p a) s t) := by
  rw [modelMoment,modelCov,fourth_entry (by
    simp only [diagonalMap,fromBlocks_transpose,transpose_smul,transpose_zero,
      (U.p_proj a).symm,(U.q_proj a).symm])]
  let B := (√(m:ℝ))⁻¹ • U.p a
  change B s.1 s.2 * B t.1 t.2 +
    (B s.1 t.1 * B s.2 t.2 + B s.1 t.2 * B s.2 t.1) = _
  simp only [B,Matrix.smul_apply,smul_eq_mul,symSquare,Matrix.of_apply,
    mul_mul_mul_comm (√(m:ℝ))⁻¹ _ (√(m:ℝ))⁻¹,← mul_inv,Real.mul_self_sqrt (Nat.cast_nonneg m)]
  ring

lemma quartic_entry (a : A) (s t : I × I) :
    U.quartic a s t = (D.part a).mean (fun w =>
      U.u a w s.1 () * U.u a w s.2 () * (U.u a w t.1 () * U.u a w t.2 ())) -
      (m:ℝ)⁻¹ * (U.p a s.1 s.2 * U.p a t.1 t.2 + 2 * symSquare (U.p a) s t) := by
  rw [quartic,pluck,Matrix.of_apply,dev_entry,model_quartic]
  simp only [Corners,Fintype.prod_prod_type,Fintype.prod_bool]
  rfl

end Coordinates

end Subthree.Frob.Residual.Retain
