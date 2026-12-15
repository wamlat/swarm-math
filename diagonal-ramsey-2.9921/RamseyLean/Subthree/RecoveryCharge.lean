import Subthree.RecoveryExposure

/-! Uniform and refined bounds for the normalized projection pairing in one cell. -/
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
open Localize (prodVec productRows kron_product)
variable (x : W → Vec K)

def charge (a : A) :=
  ⟪encode (D.part a) (D.part a) (kernel x),(U.factors a).E 0⟫ / (m:ℝ)

lemma charge_le (a : A) (hx : ∀ w, ‖x w‖^2 ≤ C*(m:ℝ)) :
    U.charge x a ≤ C := by
  have hp := (U.factors a).isProj 0
  rw [charge,projection_cross _ _ hp,div_le_iff₀ U.size]
  have hu := hp.bound (analysis (D.part a) x)
  rw [one_mul] at hu
  apply (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
  rw [analysis_norm]
  exact (D.part a).mean_le hx

lemma feature_exposure (a : A) (hy : ∀ w, ‖y w‖^2 ≤ b*√(m:ℝ)) :
    ‖cross (D.part a) x (U.input a)‖^2 ≤
      (m:ℝ) * exposure (D.part a) x y z b δ := by
  have hp : ‖U.p a‖^2 ≤ b/δ * (m:ℝ) := by
    have h := retained_mass (U.quad a) (Real.sqrt_pos.mpr U.size) U.threshold hy
    rwa [Real.sq_sqrt U.size.le] at h
  apply (cross_feature (D.part a) x (U.u a) (U.v a) (U.p a) U.size).trans
  conv_rhs => rw [exposure,mul_add]
  exact add_le_add (exposure_scale (size_lower U.size) hp _)
    (mul_le_mul_of_nonneg_left (add_le_add (U.linear_cross x a) (U.square_cross x a))
      U.size.le)

end Coordinates

end Subthree.Frob.Residual.Retain
