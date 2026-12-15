import Subthree.RunRawCone

/-! A bounded congruence preserves positivity and controls the trace and Frobenius distance. -/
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
variable {f : W → ℝ} {d a : ℝ} {m k : ℕ}
open Ent.Normal (Near answer)
variable {J₀ : Matrix I I ℝ} {T : V → Matrix I I ℝ} {g : V → ℝ}

lemma congr_trace (hj : Op J₀ a) (hp : P.PosSemidef) :
    (J₀ * P * J₀ᵀ).trace ≤ a^2 * P.trace := by
  obtain ⟨s⟩ := positive_root hp
  have h := pow_le_pow_left₀ (norm_nonneg _) (hj s.S) 2
  rw [mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    inner_trace,inner_trace,Matrix.trace_mul_comm (J₀ * s.S)ᵀ,
    Matrix.transpose_mul,s.symm,s.square,Matrix.mul_assoc,← Matrix.mul_assoc s.S,s.square] at h
  rwa [Matrix.mul_assoc]

lemma congr_error (hj : Op J₀ a) (ha : 0 ≤ a) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (M P : Matrix I I ℝ) :
    ‖d • (J₀*M*J₀ᵀ) - d • (J₀*P*J₀ᵀ)‖ ≤ a^2 * ‖M-P‖ := by
  rw [← smul_sub,← Matrix.sub_mul,← Matrix.mul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd.1,
    sq,mul_assoc a a]
  apply (mul_le_of_le_one_left (norm_nonneg _) hd.2).trans
  exact (Op.right (Op.transpose hj ha) ha _).trans (mul_le_mul_of_nonneg_left (hj _) ha)

lemma congr_positive (hp : P.PosSemidef) (hd : 0 ≤ d) (J₀ : Matrix I I ℝ) :
    (d • (J₀*P*J₀ᵀ)).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using!
    (hp.mul_mul_conjTranspose_same J₀).smul hd

end Subthree.Frob.Residual.Retain
