import Subthree.SamplingProcess

/-! Recover the first conditional law and all later conditional laws from a first-vertex decomposition. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

lemma first (κ : V → Weights (Fin k → V)) (hd : Ent.Density θ ρ D) :
    Step (branch θ κ) ρ D 0 (fun _ => θ) := by
  refine ⟨fun _ _ _ => rfl,fun _ _ => hd,?_⟩
  intro f hf
  rw [← (branch θ κ).mean_const ((branch θ κ).mean _)]
  apply Ent.eq_mean
  intro v _
  rw [branch_mean]
  apply Ent.eq_mean θ
  intro x _
  rw [← (κ x).mean_const (f v x)]
  exact Ent.eq_mean _ fun w _ => congrFun (hf.head (Observe.cons x w) v) x

lemma later {τ : V → (Fin k → V) → Weights V}
    (ht : ∀ x, Past u (τ x)) (h : ∀ x, 0 < θ.mass x → Step (κ x) ρ D u (τ x)) :
    Step (branch θ κ) ρ D u.succ (fun v => τ (v 0) (rest v)) := by
  refine ⟨Past.lift ht,?_,?_⟩
  · intro v hv
    change 0 < θ.mass (v 0) * (κ (v 0)).mass (rest v) at hv
    have h₁ := pos_of_mul_pos_left hv ((κ _).nonneg _)
    have h₂ := pos_of_mul_pos_right hv (θ.nonneg _)
    exact (h _ h₁).density _ h₂
  intro f hf
  rw [branch_mean,branch_mean]
  apply Ent.eq_mean θ
  intro x hx
  simp only [rest_cons]
  exact (h x hx).replace _ (hf.tail x)


end Sampling

end Subthree
