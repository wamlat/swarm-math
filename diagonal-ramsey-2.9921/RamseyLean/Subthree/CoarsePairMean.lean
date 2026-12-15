import Subthree.RunCoefficientLimit

/-! The squared norm of the conditional Gram matrix is the energy of the two-slot average. -/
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
variable {x : W → Vec K}
open Localize (prodVec productRows kron_product)
variable {ρ σ : Weights W} {B : W → V → ℝ}
open Pivot (column column_analysis)

def secondRows (x : W → Vec K) (w : W) := word fun _ : Bool => x w

lemma second_energy (ρ : Weights W) (x : W → Vec K) :
    ‖encode ρ ρ (kernel x)‖^2 = ‖meanVec ρ (secondRows x)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,encode_inner,← Weights.avg_rows,mean_square]
  apply congrArg ρ.avg
  funext a b
  simp only [kernel,secondRows,word_inner,Fintype.prod_bool]

lemma scale_bound (D : Split μ A) (ν : Weights V) (T : W → V → ℝ)
    (hn : 0 < n) (hr : n ≤ r) :
    D.law.mean (fun a => (n * ‖encode (D.part a) ν (fun w v => T w v / r) *
      (encode (D.part a) ν (fun w v => T w v / r))ᵀ‖)^2) ≤
      D.energy (secondRows (Residual.raw ν T r)) := by
  apply D.law.mean_mono
  intro a
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) 2).trans_eq
  rw [scaled_covariance _ _ _ (hn.trans_le hr),second_energy]
  rfl

end Subthree.Frob.Residual.Retain
