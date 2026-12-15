import Subthree.MaskedResponseFit

/-! Normalize the masked array so that its response is exactly the negative coarse quadratic coefficient before congruence. -/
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

def rowMultiplier (μ : Weights W) (f : W → ℝ) (n r : ℝ) := √n / r / μ.mean f

omit [Fintype I] [Fintype V] in
lemma masked_identity (h : Ent.DensityLaw μ ρ f) (hf : 0 < μ.mean f)
    (hi : ∀ w, f w = 0 ∨ f w = 1) (hr : 0 ≤ r) (y : W → Vec I) (B : W → V → ℝ)
    (v : V) (n : ℝ) :
    -Quad.flatten (signal ρ (productRows y y) (fun w a => B w a / r) n v) =
      answer μ B (maskedRows (rowMultiplier μ f n r) f y) v := by
  rw [signal_density h hf,answer]
  congr 1
  ext a b
  change ((√n / r / μ.mean f) • response μ (fun w => f w • productRows y y w) B v)
    (a,b) () = _
  rw [Matrix.smul_apply,smul_eq_mul,response_entry,Quad.cov_entry,← Weights.mean_scale]
  apply congrArg μ.mean
  funext w
  simp only [maskedRows,rowMultiplier,Matrix.smul_apply,smul_eq_mul,productRows,prodVec,
    box,Tensor.vec,Matrix.of_apply,Equiv.refl_symm,Equiv.refl_apply]
  have hs := Real.sq_sqrt (by positivity : 0 ≤ √n / r / μ.mean f)
  rcases hi w with hw|hw
  · simp [hw]
  rw [hw]
  linear_combination -B w v * y w a () * y w b () * hs

end Subthree.Frob.Residual.Retain
