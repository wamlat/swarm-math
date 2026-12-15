import Subthree.RecoveryProjected

/-! Condition on a cell by inserting a scalar row mask in the second factor of a cross moment. -/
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

omit [Fintype K] [Fintype I] in
lemma cross_density {ρ : Weights W} {f : W → ℝ} (h : Ent.DensityLaw μ ρ f)
    (x : W → Vec K) (y : W → Vec I) :
    cross μ x (fun w => f w • y w) = μ.mean f • cross ρ x y := by
  ext k i
  simp only [cross_entry,Matrix.smul_apply,smul_eq_mul]
  rw [← Weights.mean_scale,Weights.mean,Weights.mean]
  apply sum_congr rfl
  intro w _
  calc
    _ = μ.mass w * f w * (x w k () * y w i ()) := by ring
    _ = _ := by rw [h.masses]; ring

lemma cross_constant (hb : 0 ≤ b) (hv : Variance μ x b) {f : W → ℝ}
    (hf : ∀ w, |f w| ≤ 1) :
    ‖cross μ x (fun w => f w • entryVec 1)‖^2 ≤ b := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (Op.transpose (hv.analysis_op hb)
    (Real.sqrt_nonneg _) (analysis μ (fun w => f w • entryVec 1))) 2).trans
  rw [mul_pow,Real.sq_sqrt hb,analysis_norm]
  apply mul_le_of_le_one_right hb
  apply μ.mean_le
  intro w
  rw [norm_smul,mul_pow,← real_inner_self_eq_norm_sq (x := entryVec 1),entry_inner,one_mul,
    mul_one,Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hf w)

end Subthree.Frob.Residual.Retain
