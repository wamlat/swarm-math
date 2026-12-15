import Subthree.EntropySupporting

/-! A maximizer coincides with the exponential tilt of its supporting function. The entropy gap controls the difference from the supporting plane. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

lemma Maximizes.fixed (h : Maximizes θ ρ Ψ T) (hs : Supports Ψ G B) (ht : 0 ≤ T) :
    ρ = expLaw θ (fun i => T*G ρ i) := by
  apply expLaw_unique h.1
  intro σ ha
  rw [Weights.mean_scale,Weights.mean_scale]
  have hu := mul_le_mul_of_nonneg_left (hs.tangent ρ σ) ht
  linarith only [hu,h.2 σ ha]

lemma Maximizes.density (h : Maximizes θ ρ Ψ T) (hs : Supports Ψ G B)
    (ht : 0 ≤ T) (hb : 0 ≤ B) : Density ρ θ (2*(T*B)) := by
  have hx : ∀ i, |T*G ρ i| ≤ T*B := by
    intro i
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hs.bound ρ i) ht
  exact (h.fixed hs ht).symm ▸ expLaw_density θ (mul_nonneg ht hb) hx

lemma Maximizes.gap (h : Maximizes θ ρ Ψ T) (hs : Supports Ψ G B)
    (ht : 0 ≤ T) (ha : AC σ ρ) :
    T*(Ψ σ - Ψ ρ - (σ.mean (G ρ) - ρ.mean (G ρ))) ≤ KL σ ρ := by
  have hh : AC σ θ := fun i hi => h.1 i (ha i hi)
  have he := expLaw_gap (h.fixed hs ht) hh
  rw [Weights.mean_scale,Weights.mean_scale] at he
  linarith only [h.2 σ hh,he]

theorem Supports.selection (hs : Supports Ψ G B) (hb : 0 ≤ B) (θ : Weights V) (ht : 0 ≤ T) :
    ∃ ρ, Density ρ θ (2*(T*B)) ∧ ∀ σ, AC σ ρ →
      T*(Ψ σ - Ψ ρ - (σ.mean (G ρ) - ρ.mean (G ρ))) ≤ KL σ ρ := by
  obtain ⟨ρ,h⟩ := maximum θ hs.continuous T
  exact ⟨ρ,h.density hs ht hb,fun _ ha => h.gap hs ht ha⟩


end Ent

end Subthree
