import Subthree.RecoveryCharge

/-! Cellwise polar substitution with the cost separated into a finite pairing and a covariance discrepancy. -/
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

theorem charge_bound (a : A) (hy : ∀ w, ‖y w‖^2 ≤ b*√(m:ℝ))
    (hx : ‖encode (D.part a) (D.part a) (kernel x)‖ ≤ C) :
    U.charge x a ≤ exposure (D.part a) x y z b δ + C * U.delta a := by
  rw [charge,div_le_iff₀' U.size,mul_add,mul_left_comm (m:ℝ) C]
  let X := encode (D.part a) (D.part a) (kernel x)
  let H := encode (D.part a) (D.part a) (kernel (U.input a))
  have hf : ⟪X,H⟫ ≤ (m:ℝ) * exposure (D.part a) x y z b δ := by
    rw [cross_kernel]
    exact U.feature_exposure x a hy
  have ht := (inner_le X ((U.factors a).E 0 - H)).trans
    (mul_le_mul hx ((norm_sub_rev _ _).le.trans (U.gram_bound a)) (norm_nonneg _)
      ((norm_nonneg _).trans hx))
  rw [inner_sub_right] at ht
  exact (sub_le_iff_le_add'.mp ht).trans (add_le_add_left hf _)

lemma projection_charge :
    ⟪encode μ μ (kernel x),U.proj⟫ / (m:ℝ) = D.law.mean (U.charge x) := by
  rw [proj,D.projection_pairing,div_eq_mul_inv,← Weights.mean_right]
  rfl

end Coordinates

end Subthree.Frob.Residual.Retain
