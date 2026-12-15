import Subthree.EntropyVariance

/-! Add the squared norm of the mean to a convex potential. The increase above its supporting plane splits exactly. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

open Frob Tensor Residual
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] {z : V → Vec I} {C : ℝ}

def meanSlope (z : V → Vec I) (ρ : Weights V) (i : V) :=
  2*⟪meanVec ρ z,z i⟫

lemma meanSlope_bound (hz : ∀ i, ‖z i‖ ≤ C) (ρ : Weights V) (i : V) :
    |meanSlope z ρ i| ≤ 2*C^2 := by
  have hq : ‖meanVec ρ z‖ ≤ C :=
    (Quad.Partition.norm_average ρ z).trans (ρ.mean_le hz)
  rw [meanSlope,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),pow_two]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hq (hz i) (norm_nonneg _) ((norm_nonneg _).trans hq))) (by norm_num)

lemma meanSlope_gap (z : V → Vec I) (ρ σ : Weights V) :
    ‖meanVec σ z‖^2 - ‖meanVec ρ z‖^2 -
      (σ.mean (meanSlope z ρ) - ρ.mean (meanSlope z ρ)) =
        ‖meanVec σ z - meanVec ρ z‖^2 := by
  unfold meanSlope
  rw [Weights.mean_scale,Weights.mean_scale,← mean_test,← mean_test,
    real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm (meanVec σ z)]
  ring

def withMean (z : V → Vec I) (Ψ : Weights V → ℝ) (ρ : Weights V) :=
  ‖meanVec ρ z‖^2 + Ψ ρ

def withSlope (z : V → Vec I) (G : Weights V → V → ℝ) (ρ : Weights V) (i : V) :=
  meanSlope z ρ i + G ρ i

lemma withMean_gap (z : V → Vec I) (Ψ : Weights V → ℝ)
    (G : Weights V → V → ℝ) (ρ σ : Weights V) :
    withMean z Ψ σ - withMean z Ψ ρ -
      (σ.mean (withSlope z G ρ) - ρ.mean (withSlope z G ρ)) =
    ‖meanVec σ z - meanVec ρ z‖^2 + (Ψ σ - Ψ ρ - (σ.mean (G ρ) - ρ.mean (G ρ))) := by
  unfold withMean withSlope
  rw [Weights.mean_add,Weights.mean_add,← meanSlope_gap]
  ring


end Ent

end Subthree
