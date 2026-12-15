import Subthree.RunCoarseGraph

/-! Columns of a raw coefficient array are weighted responses at the square-root scale. -/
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

def signal (ρ : Weights W) (x : W → Vec K) (B : W → V → ℝ) (n : ℝ) (v : V) :=
  √n • response ρ x B v

omit [Fintype K] [Fintype V] in
lemma signal_entry (ρ : Weights W) (x : W → Vec K) (B : W → V → ℝ) (n : ℝ) (v : V)
    (k : K) : signal ρ x B n v k () = √n * ρ.mean fun w => B w v * x w k () := by
  rw [signal,Matrix.smul_apply,smul_eq_mul,response_entry]

omit [Fintype K] in
lemma signal_raw (ρ : Weights W) (ν : Weights V) (x : W → Vec K) (B : W → V → ℝ)
    (n : ℝ) (hr : 0 < r) (v : V) (k : K) :
    √(ν.mass v) * signal ρ x (fun w a => B w a / r) n v k () =
      (√n/√r) * meanVec ρ (productRows x (Residual.raw ν B r)) (k,v) () := by
  simp only [signal_entry,Weights.mean,meanVec,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,productRows,prodVec,box,Tensor.vec,Matrix.of_apply,Equiv.refl_symm,
    Equiv.refl_apply,Residual.raw,mul_sum]
  apply sum_congr rfl
  intro w _
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

end Subthree.Frob.Residual.Retain
