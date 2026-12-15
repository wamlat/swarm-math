import Subthree.EntropySlope

/-! Select a law controlling the covariance of the vector and the error of an additional convex test at once. -/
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

lemma Supports.withMean (hs : Supports Ψ G B) (hz : ∀ i, ‖z i‖ ≤ C) :
    Supports (Ent.withMean z Ψ) (withSlope z G) (2*C^2+B) := by
  constructor
  · intro ρ i
    exact (abs_add_le _ _).trans (add_le_add (meanSlope_bound hz ρ i) (hs.bound ρ i))
  intro ρ σ
  apply sub_nonneg.mp
  rw [withMean_gap]
  exact add_nonneg (sq_nonneg _) (sub_nonneg.mpr (hs.tangent ρ σ))

theorem Supports.regular (hs : Supports Ψ G B) (hb : 0 ≤ B)
    (hz : ∀ i, ‖z i‖ ≤ C) (θ : Weights V) (ht : 0 < T) :
    ∃ ρ, Density ρ θ (2*(T*(2*C^2+B))) ∧ MeanStable ρ z T ∧
      Variance ρ (fun i => z i - meanVec ρ z) T⁻¹ ∧
      ∀ σ, AC σ ρ → T*(Ψ σ - Ψ ρ - (σ.mean (G ρ) - ρ.mean (G ρ))) ≤ KL σ ρ := by
  obtain ⟨ρ,hρ,hh⟩ := (hs.withMean hz).selection (by positivity) θ ht.le
  simp_rw [withMean_gap] at hh
  have hm : MeanStable ρ z T := by
    intro σ ha
    apply le_trans _ (hh σ ha)
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sub_nonneg.mpr (hs.tangent ρ σ))) ht.le
  refine ⟨ρ,hρ,hm,hm.variance ht,fun σ ha => ?_⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) ht.le).trans (hh σ ha)


end Ent

end Subthree
