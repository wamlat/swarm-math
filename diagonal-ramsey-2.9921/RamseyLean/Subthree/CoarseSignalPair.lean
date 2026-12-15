import Subthree.CoarseKernel

/-! For a conditional coefficient the graph scale cancels, leaving only the inverse mass of the ancestor. -/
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

lemma pair_moment_eq (ν : Weights V) (n : ℝ) (z : V → Vec K) (p : ℕ) :
    pairMoment ν n z p = n^(4*p) * gramMoment ν z (4*p) := by
  simp only [pairMoment,gramMoment,kernel,mul_pow,Weights.mean_scale,Weights.avg_rows]

lemma signal_pair (h : Ent.DensityLaw μ ρ f) (hf : 0 < μ.mean f)
    (x : W → Vec K) (B : W → V → ℝ) (ν : Weights V) (hn : 0 < n) (r : ℝ) (p : ℕ) :
    pairMoment ν n (signal ρ x (fun w v => B w v / r) n) p =
      ((n/r/(μ.mean f))^2)^(4*p) *
        gramMoment ν (response μ (fun w => f w • x w) B) (4*p) := by
  have hs : n * (√n/r/(μ.mean f) * (√n/r/(μ.mean f))) = (n/r/(μ.mean f))^2 := by
    rw [← sq,div_pow,div_pow,Real.sq_sqrt hn.le,div_pow,div_pow]
    ring
  simp only [pairMoment,signal_density h hf,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,hs,mul_pow,Weights.mean_scale,gramMoment,Weights.avg_rows,kernel]

end Subthree.Frob.Residual.Retain
