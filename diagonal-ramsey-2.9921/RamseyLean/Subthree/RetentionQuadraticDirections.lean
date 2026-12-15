import Subthree.RetentionLinearCapture

/-! A fourth-moment estimate for the error in a square after a projection in the pivot variable. -/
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
variable {m k l : ℕ} {x : W → Vec J} {M : Matrix J I ℝ}

omit [DecidableEq W] [DecidableEq J]

lemma mixed_directions (hx : Quad.SG μ x m k C) (u v : Vec J) :
    μ.mean (fun i => ⟪x i,u⟫^2 * ⟪x i,v⟫^2) ≤
      (C*2*‖u‖^2 / √(m:ℝ)) * (C*2*‖v‖^2 / √(m:ℝ)) := by
  have hc := zero_le_one.trans hx.one
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply (Variation.cs μ (fun i => ⟪x i,u⟫^2) (fun i => ⟪x i,v⟫^2)).trans
  simp only [← pow_mul]
  apply mul_le_mul _ _ (μ.mean_nonneg fun _ => (show Even (2*2 : ℕ) from ⟨2,rfl⟩).pow_nonneg _) (sq_nonneg _)
  · simpa only [Nat.cast_ofNat] using hx.directions u 2
  simpa only [Nat.cast_ofNat] using hx.directions v 2

lemma square_difference (hx : Quad.SG μ x m k C) (u v : Vec J) :
    μ.mean (fun i => (⟪x i,u⟫^2 - ⟪x i,v⟫^2)^2) ≤
      (C*2*‖u+v‖^2 / √(m:ℝ)) * (C*2*‖u-v‖^2 / √(m:ℝ)) := by
  simpa only [inner_add_right,inner_sub_right,sq_sub_sq,mul_pow] using
    mixed_directions hx (u+v) (u-v)

end Subthree.Frob.Residual.Retain
