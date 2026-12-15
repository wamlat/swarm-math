import Subthree.FeatureStable

/-! Read the mean-square deviation and centered covariance in the original weighted coordinates. -/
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

def expect (ρ : Weights W) (Q : W → V → ℝ) (y : V) :=
  ρ.mean (fun v => Q v y)

lemma view_mean (ρ : Weights W) (ν : Weights V) (Q : W → V → ℝ) :
    meanVec ρ (view ν Q) = Pivot.scalar ν (expect ρ Q) := by
  ext y j
  simp only [meanVec,view,Pivot.scalar,Tensor.vec,Matrix.of_apply,Matrix.sum_apply,expect,
    Matrix.smul_apply,smul_eq_mul,Weights.mean,mul_sum,mul_left_comm (ρ.mass _)]

lemma scalar_sub (ν : Weights V) (f g : V → ℝ) :
    Pivot.scalar ν f - Pivot.scalar ν g = Pivot.scalar ν (fun y => f y - g y) := by
  ext y j
  simp only [Pivot.scalar,Tensor.vec,Matrix.of_apply,Matrix.sub_apply,mul_sub]

lemma Tracks.energy (h : Tracks z ν Q a) (hr : Ent.RegularLaw ρ z n)
    (hn : 0 < n) (ha : 0 < a) (hc : Close τ ρ n) :
    ν.mean (fun y => (expect τ Q y - expect ρ Q y)^2) ≤ (eps n ^ 22 / a)^2 := by
  have ht := pow_le_pow_left₀ (norm_nonneg _) (h.mean hr hn ha hc) 2
  rw [view_mean,view_mean,scalar_sub,scalar_sq] at ht
  exact ht

lemma Tracks.variance (h : Tracks z ν Q a) (hr : Ent.RegularLaw ρ z n)
    (hn : 0 < n) (ha : 0 < a) :
    Variance ρ (fun v => Pivot.scalar ν (fun y => Q v y - expect ρ Q y)) (√(n:ℝ)*a^2)⁻¹ := by
  have ht := (h.stable hr).variance (by positivity)
  rw [view_mean] at ht
  simp only [view,scalar_sub] at ht
  exact ht


end Features

end Subthree
