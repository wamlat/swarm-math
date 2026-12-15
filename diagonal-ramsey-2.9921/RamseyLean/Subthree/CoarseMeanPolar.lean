import Subthree.CoarsePairMean

/-! Control the real response on all labels by Cauchy–Schwarz against the second-moment energy. -/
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
open Localize (productRows product_kernel kron_product)
open Pivot (column column_analysis)
variable (B : W → V → ℝ) (ρ σ : Weights W)

def polarLoss (ν : Weights V) :=
  D.law.mean fun a => ν.mean fun v =>
    ‖response (D.part a) (U.input a) B v - U.target B a v‖^2

lemma polarLoss_bound (ν : Weights V)
    (hb : D.law.mean (fun a => ((m:ℝ) * ‖encode (D.part a) ν B *
      (encode (D.part a) ν B)ᵀ‖)^2) ≤ C)
    (hd : C * D.law.mean (fun a => U.delta a^2) ≤ ε^2) (he : 0 ≤ ε) :
    U.polarLoss B ν ≤ ε := by
  apply (D.law.mean_mono fun a =>
    U.target_cost B ν a (le_refl _)).trans
  apply le_of_sq_le_sq _ he
  apply (Variation.cs D.law _ _).trans
  exact (mul_le_mul_of_nonneg_right hb (D.law.mean_nonneg (fun _ => sq_nonneg _))).trans hd

end Coordinates

end Subthree.Frob.Residual.Retain
