import Subthree.CoarseSignalPair

/-! A row mask of absolute value at most one cannot increase an even Gram moment. -/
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
open Sections (twice order order_even twice_bound doubleCost)
variable {p : ℕ} {D H a : ℝ} {f : W → ℝ}

lemma mask_power (μ : Weights W) (x : W → Vec K) (he : Even p) (hf : ∀ w, |f w| ≤ 1) :
    gramMoment μ (fun w => f w • x w) p ≤ gramMoment μ x p := by
  apply Weights.avg_mono
  intro v w
  rw [kernel,kernel,real_inner_smul_left,real_inner_smul_right,← mul_assoc,mul_pow]
  apply mul_le_of_le_one_left (he.pow_nonneg _)
  rw [← he.pow_abs,abs_mul]
  exact pow_le_one₀ (by positivity) ((mul_le_of_le_one_left (abs_nonneg _) (hf v)).trans (hf w))

lemma pair_map {P : Matrix I K ℝ} (hp : Op P C) (hc : 0 < C) (hn : 0 ≤ n)
    (ν : Weights V) (z : V → Vec K) (p : ℕ) :
    pairMoment ν n (fun v => P * z v) p ≤ (C^2)^(4*p) * pairMoment ν n z p := by
  rw [pair_moment_eq,pair_moment_eq,mul_left_comm ((C^2)^(4*p))]
  exact mul_le_mul_of_nonneg_left (Localize.image_moment hp hc ν z (4*p)) (by positivity)

end Subthree.Frob.Residual.Retain
