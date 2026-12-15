import Subthree.RunColumnBlocks

/-! Pointwise contractions decrease the even pair moments, including the zeroth moment convention. -/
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

omit [Fintype W] in
theorem scale_pair (ν : Weights V) (x : V → Vec K) (n : ℝ) (p : ℕ) {g : V → ℝ}
    (hg : ∀ v, g v ∈ Set.Icc (0:ℝ) 1) :
    pairMoment ν n (fun v => g v • x v) p ≤ pairMoment ν n x p := by
  rw [pair_moment_eq,pair_moment_eq]
  have he := (by decide : Even 4).mul_right p
  apply mul_le_mul_of_nonneg_left _ (he.pow_nonneg _)
  exact mask_power ν x he fun v => by rw [abs_of_nonneg (hg v).1]; exact (hg v).2

lemma zero_pair (ν : Weights V) (K : Type) [Fintype K] (n : ℝ) (p : ℕ) :
    pairMoment ν n (fun _ => (0 : Vec K)) p ≤ 1 := by
  cases p
  · simp [pairMoment,Weights.mean_const]
  simp [pairMoment,Weights.mean_const]

end Subthree.Frob.Residual.Retain
