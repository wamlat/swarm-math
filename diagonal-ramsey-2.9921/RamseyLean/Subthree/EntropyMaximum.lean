import Subthree.ExponentialEntropy

/-! Existence of the finite regularized maximum on the closed face determined by the support of a reference law. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

lemma closed_ac (θ : Weights V) : IsClosed {ρ : Weights V | AC ρ θ} := by
  classical
  let S := univ.filter (fun i => 0 < θ.mass i)
  have he : {ρ : Weights V | AC ρ θ} = {ρ : Weights V | ρ.carried S} := by
    ext ρ
    constructor
    · intro h i hi
      apply le_antisymm _ (ρ.nonneg _)
      exact le_of_not_gt fun hp => hi (mem_filter.mpr ⟨mem_univ _,h i hp⟩)
    intro h i hi
    by_contra hn
    exact hi.ne' (h i (by simp [S,hn]))
  rw [he]
  exact Weights.carried_closed S

lemma continuous_KL (θ : Weights V) : Continuous (fun ρ => KL ρ θ) := by
  unfold KL Weights.mean
  simp only [mul_sub]
  refine continuous_finsetSum _ fun i _ => ?_
  exact (Real.continuous_mul_log.comp (Weights.continuous_mass i)).sub
    ((Weights.continuous_mass i).mul continuous_const)

def Maximizes (θ ρ : Weights V) (Ψ : Weights V → ℝ) (T : ℝ) :=
  AC ρ θ ∧ ∀ σ : Weights V, AC σ θ → T*Ψ σ - KL σ θ ≤ T*Ψ ρ - KL ρ θ

lemma maximum (θ : Weights V) (h : Continuous Ψ) (T : ℝ) :
    ∃ ρ, Maximizes θ ρ Ψ T := by
  obtain ⟨ρ,hρ,hm⟩ := (closed_ac θ).isCompact.exists_isMaxOn ⟨θ,same θ⟩
    ((h.const_mul T).sub (continuous_KL θ)).continuousOn
  exact ⟨ρ,hρ,fun _ hs => hm hs⟩


end Ent

end Subthree
