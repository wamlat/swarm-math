import Subthree.FeaturePairing

/-! Scalar averages of observed blocks inherit the sharper bound for means. -/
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

lemma scalar_one (ν : Weights V) : ‖Pivot.scalar ν (fun _ => 1)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,scalar_sq,Weighted.energy]
  simp only [one_pow,Weights.mean_const]

lemma mean_all (ν : Weights V) (τ : Weights W) (Q : W → V → ℝ) :
    τ.mean (fun v => ν.mean (Q v)) =
      ⟪Pivot.scalar ν (fun _ => 1),meanVec τ (view ν Q)⟫ := by
  simp only [mean_test,view,scalar_inner,one_mul]

theorem Tracks.average (h : Tracks z ν Q a) (hr : Ent.RegularLaw ρ z n)
    (hn : 0 < n) (ha : 0 < a) (hc : Close τ ρ n) :
    |τ.mean (fun v => ν.mean (Q v)) - ρ.mean (fun v => ν.mean (Q v))| ≤ eps n ^ 22 / a := by
  rw [mean_all,mean_all,← inner_sub_right]
  apply (abs_real_inner_le_norm _ _).trans
  rw [scalar_one,one_mul]
  exact h.mean hr hn ha hc


end Features

end Subthree
