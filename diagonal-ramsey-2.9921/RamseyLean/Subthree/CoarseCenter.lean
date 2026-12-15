import Subthree.CoarsePair

/-! An exact centering identity for the fine-cell responses, including the constant coordinate. -/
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

def centering (J : Type) (P : Matrix I I ℝ) : Vec (Feature I J) :=
  pairVec (entryVec 1) (pairVec 0 ((-(1/√2)) • Quad.vectorize P))

omit [Fintype J] in
lemma centering_sq (J : Type) [Fintype J] (P : Matrix I I ℝ) :
    ‖centering J P‖^2 = 1+‖P‖^2/2 := by
  rw [centering,pair_norm,pair_norm,← real_inner_self_eq_norm_sq (x := entryVec _),
    entry_inner,norm_zero,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sq,div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Quad.vectorize_norm]
  ring

omit [Fintype I] [Fintype V] in
lemma signal_map (ρ : Weights W) (x : W → Vec K) (B : W → V → ℝ)
    (n : ℝ) (A : Matrix I K ℝ) (v : V) :
    signal ρ (fun w => A*x w) B n v = A*signal ρ x B n v := by
  rw [column_signal,column_signal,analysis_map,transpose_mul,transpose_transpose,
    Matrix.mul_smul,Matrix.mul_assoc]

omit [Fintype V] [Fintype I] [Fintype J] in
lemma feature_response (ρ : Weights W) (B : W → V → ℝ) (n : ℝ)
    (P : Matrix I I ℝ) (y : W → Vec I) (z : W → Vec J) (v : V) :
    response ρ (fun w => feature n P (y w) (z w)) B v =
    packCoeff (signal ρ z B n v) (signal ρ (productRows y y) B n v) +
      ρ.mean (fun w => B w v) • centering J P := by
  ext (_|(_|s))
  · rw [response_entry]
    change ρ.mean (fun w => B w v * 1) = 0 + ρ.mean (fun w => B w v) * 1
    simp
  · rw [response_entry]
    rename_i j _
    change ρ.mean (fun w => B w v * (√n * z w j ())) =
      signal ρ z B n v j () + ρ.mean (fun w => B w v) * 0
    rw [signal_entry,mul_zero,add_zero,← Weights.mean_scale]
    simp only [mul_left_comm (√n)]
  rw [response_entry]
  change ρ.mean (fun w => B w v *
    (1/√2 * (√n * Quad.lifted (y w) s () - Quad.vectorize P s ()))) =
    1/√2 * signal ρ (productRows y y) B n v s () +
      ρ.mean (fun w => B w v) * (-(1/√2) * Quad.vectorize P s ())
  rw [signal_entry,← Weights.mean_scale,← Weights.mean_scale,← Weights.mean_right,
    ← Weights.mean_add]
  congr 1
  funext w
  rw [lifted_product,productRows]
  ring

end Subthree.Frob.Residual.Retain
