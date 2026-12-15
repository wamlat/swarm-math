import Subthree.FeatureDensity

/-! Recover the mean and covariance controls after undoing the scaling of a block. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Features
open _root_.Matrix Rates
variable {I J K W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype W] [Fintype V]
  {μ σ ρ τ : Weights W} {ν γ : Weights V}
  {n : ℕ} {B C D : ℝ} {z : W → Vec I} {x : W → Vec J} {y : W → Vec K}

open Residual.Pivot Ent.Normal
variable {π₀ : Weights W} {γ₀ : Bool → Weights V}
  {P : W → W → ℝ} {H : Bool → W → V → ℝ}
  {Q : W → V → ℝ} {ξ a b : ℝ}

omit [Fintype I] in
lemma mean_smul (ρ : Weights W) (x : W → Vec I) (a : ℝ) :
    meanVec ρ (fun w => a • x w) = a • meanVec ρ x := by
  simp only [meanVec,Finset.smul_sum,smul_comm a]

lemma scaled_gap (ρ τ : Weights W) (x : W → Vec I) (a : ℝ) :
    ‖meanVec τ (fun w => a • x w) - meanVec ρ (fun w => a • x w)‖ =
      |a| * ‖meanVec τ x - meanVec ρ x‖ := by
  rw [mean_smul,mean_smul,← smul_sub,norm_smul,Real.norm_eq_abs]

lemma Tracks.stable (h : Tracks z ν Q a) (hr : Ent.RegularLaw ρ z n) :
    Ent.MeanStable ρ (view ν Q) (√(n:ℝ)*a^2) := by
  intro τ hc
  have h' := Block.stable h hr.stable (Real.sqrt_nonneg _) τ hc
  rw [scaled_gap,mul_pow,sq_abs,← mul_assoc] at h'
  exact h'

lemma Tracks.mean (h : Tracks z ν Q a) (hr : Ent.RegularLaw ρ z n)
    (hn : 0 < n) (ha : 0 < a) (hc : Close τ ρ n) :
    ‖meanVec τ (view ν Q) - meanVec ρ (view ν Q)‖ ≤ eps n ^ 22 / a := by
  have h' := Block.mean h hr hn hc
  rw [scaled_gap,abs_of_pos ha,mul_comm] at h'
  exact (le_div_iff₀ ha).mpr h'


end Features

end Subthree
