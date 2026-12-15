import Subthree.RecoverySupport

/-! Normalize the loss by the graph power. The estimate uses only the square of the one packed generator. -/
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

lemma recover_gram (hy : Quad.SG μ y m k C) :
    ‖(Quad.features μ y y * (Quad.features μ y y)ᵀ)*(1-U.proj)‖^2 ≤ 16*C^2*C*k*δ := by
  rw [Quad.feature_kernel]
  simpa only [Matrix.one_mul,pow_two] using
    U.capture_square hy hy (Localize.Fork.identity_op I)

theorem recover_features (hy : Quad.SG μ y m k C) :
    ‖(1-U.proj) * ((√(m:ℝ))⁻¹ • Quad.features μ y y)‖^2 ≤
      k * √(16*C^2*C*k*δ) := by
  obtain ⟨P,_,hp,hb⟩ := hy.supported
  have ht := U.size
  have he := (projection_gram_loss U.isProj.compl hp).trans
    (mul_le_mul hb (Real.le_sqrt_of_sq_le (U.recover_gram hy)) (norm_nonneg _)
      (by positivity))
  rw [Matrix.mul_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,Real.sq_sqrt ht.le]
  exact (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr ht.le)).trans_eq (by field_simp)


end Coordinates

end Subthree.Frob.Residual.Retain
