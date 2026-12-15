import Subthree.RunMixedCone

/-! The unwhitened quadratic response is symmetric for every choice of weights. -/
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

omit [Fintype I] [Fintype V] in
lemma signal_symm (ρ : Weights W) (y : W → Vec I) (B : W → V → ℝ) (n : ℝ) (v : V) :
    (Quad.flatten (signal ρ (productRows y y) B n v))ᵀ =
    Quad.flatten (signal ρ (productRows y y) B n v) := by
  ext a b
  change signal ρ (productRows y y) B n v (b,a) () =
    signal ρ (productRows y y) B n v (a,b) ()
  simp only [signal_entry,productRows,prodVec,box,Tensor.vec,Matrix.of_apply,
    Equiv.refl_symm,Equiv.refl_apply,mul_comm (y _ b ())]

lemma packed_bound (u : Vec J) (T : Vec (I × I)) (h : ‖packCoeff u T‖ ≤ b) :
    ‖u‖ ≤ b ∧ ‖-Quad.flatten T‖ ≤ 2*b := by
  have hb := (norm_nonneg _).trans h
  have he := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [pack_norm] at he
  rw [norm_neg,Quad.flatten,flat_norm]
  constructor
  · exact le_of_sq_le_sq (by linarith [sq_nonneg ‖T‖]) hb
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖u‖]) (by positivity)

end Subthree.Frob.Residual.Retain
