import Subthree.SamplingSteps

/-! Join successive draws under a common log density bound and compose changes of the reference law. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

theorem prepend (hd : Ent.Density θ ρ D)
    (h : ∀ x, 0 < θ.mass x → Process (κ x) ρ D) :
    Process (branch θ κ) ρ D := by
  intro u
  cases u using Fin.cases
  · exact ⟨_,first κ hd⟩
  next u =>
    have hh (x : V) : ∃ τ, Past u τ ∧ (0 < θ.mass x → Step (κ x) ρ D u τ) := by
      by_cases hx : 0 < θ.mass x
      · obtain ⟨τ,hτ⟩ := h x hx u
        exact ⟨τ,hτ.past,fun _ => hτ⟩
      exact ⟨fun _ => ρ,fun _ _ _ => rfl,fun hv => (hx hv).elim⟩
    choose τ ht hτ using hh
    exact ⟨_,later ht hτ⟩

lemma Process.change (h : Process π₀ μ a) (hd : Ent.Density μ ρ b) :
    Process π₀ ρ (a+b) := by
  intro u
  obtain ⟨τ,ht⟩ := h u
  exact ⟨τ,ht.past,fun v hv => Averaging.joint_density (ht.density v hv) hd,ht.replace⟩


end Sampling

end Subthree
