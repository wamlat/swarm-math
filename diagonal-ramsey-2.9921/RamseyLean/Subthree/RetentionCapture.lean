import Subthree.RetentionFitted

/-! The same projection captures the linear remainder and every quadratic generator to squared error linear in the spectral threshold. -/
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

lemma fits_bound (g f : W → W → ℝ) (hf : U.Fits f) :
    ‖encode μ μ g * (1-U.proj)‖^2 ≤ μ.avg (fun i w => (g i w - f i w)^2) := by
  have he : encode μ μ g * (1-U.proj) = (encode μ μ g - encode μ μ f) * (1-U.proj) := by
    rw [Matrix.sub_mul,Matrix.mul_sub (encode μ μ f),Matrix.mul_one,hf,sub_self,sub_zero]
  rw [he,← encode_sub,Weights.avg_rows]
  apply (pow_le_pow_left₀ (norm_nonneg _) ((Op.right U.isProj.compl.bound zero_le_one _).trans_eq
    (one_mul _)) 2).trans_eq
  exact encode_norm μ μ _

theorem capture_linear (hz : ∀ i, ‖z i‖^2 ≤ C*(m:ℝ)) :
    ‖encode μ μ (Tensor.kernel z) * (1-U.proj)‖^2 ≤ C*δ := by
  apply (U.fits_bound _ _ U.fit_linear).trans
  rw [Weights.avg_rows]
  exact discard_linear D z U.lin U.size U.threshold hz

theorem capture_square {x : W → Vec K} {M : Matrix K I ℝ}
    (hx : Quad.SG μ x m k C) (hy : Quad.SG μ y m l b) (hm : Op M 1) :
    ‖encode μ μ (fun i w => ⟪x i,M * y w⟫^2) * (1-U.proj)‖^2 ≤ 16*C^2*b*l*δ :=
  (U.fits_bound _ _ (U.fit_square x M)).trans
    (discard_quadratic D x y U.quad hx hy hm U.threshold)


end Coordinates

end Subthree.Frob.Residual.Retain
