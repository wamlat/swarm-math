import Subthree.RunMeanResponse

/-! An indicator mask and scalar normalization on the regular quadratic array. -/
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

def maskedRows (d : ℝ) (f : W → ℝ) (y : W → Vec I) (w : W) :=
  √d • (f w • y w)

omit [Fintype W] in
lemma masked_length (hd : 0 ≤ d) (hf : ∀ w, f w = 0 ∨ f w = 1) (w : W) (y : W → Vec I) :
    ‖maskedRows d f y w‖^2 = d * ‖y w‖^2 * f w := by
  unfold maskedRows
  rcases hf w with h|h
  · simp [h]
  rw [h,one_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt hd,mul_one]

lemma masked_average (hy : Quad.SG μ y m k C) (hd : 0 ≤ d)
    (hf : ∀ w, f w = 0 ∨ f w = 1)
    (ha : d * √(m:ℝ) * μ.mean f ≤ 1) :
    μ.mean (fun w => ‖maskedRows d f y w‖^2) ≤ C := by
  have hc := zero_le_one.trans hy.one
  calc
    _ ≤ μ.mean (fun w => d * (C * √(m:ℝ)) * f w) := by
      apply μ.mean_mono
      intro w
      rw [masked_length hd hf]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hy.length w) hd)
        (by rcases hf w with h|h <;> simp [h])
    _ = C * (d * √(m:ℝ) * μ.mean f) := by rw [Weights.mean_scale]; ring
    _ ≤ C := mul_le_of_le_one_right hc ha

end Subthree.Frob.Residual.Retain
