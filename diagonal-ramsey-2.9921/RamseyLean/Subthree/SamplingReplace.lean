import Subthree.WitnessSample

/-! Use a conditional density estimate for one draw with arbitrary parameters known at that step. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

def Stable (ρ : Weights V) (D : ℝ) (g : V → ℝ) (ε : ℝ) :=
  ∀ σ : Weights V, Ent.Density σ ρ D → |σ.mean g - ρ.mean g| ≤ ε

lemma average_error {f g : V → ℝ} (h : ∀ v, 0 < μ.mass v → |f v - g v| ≤ ε) :
    |μ.mean f - μ.mean g| ≤ ε := by
  rw [← Weights.mean_sub]
  apply (Residual.Pivot.mean_abs _ _).trans
  rw [← μ.mean_const ε]
  exact μ.mean_except h

lemma replace_step (hp : Process π₀ ρ D) {f : (Fin k → V) → V → ℝ}
    (hf : Past u f) (hs : ∀ v, Stable ρ D (f v) ε) :
    |π₀.mean (fun v => f v (v u)) - π₀.mean (fun v => ρ.mean (f v))| ≤ ε := by
  obtain ⟨τ,hτ⟩ := hp u
  rw [hτ.replace f hf]
  exact average_error fun v hv => hs v _ (hτ.density v hv)

lemma one (hp : Process π₀ ρ D) {f : V → ℝ} (hf : Stable ρ D f ε) (u : Fin k) :
    |π₀.mean (fun v => f (v u)) - ρ.mean f| ≤ ε := by
  simpa only [Weights.mean_const] using replace_step hp (u := u)
    (f := fun _ => f) (fun _ _ _ => rfl) (fun _ => hf)

lemma Stable.mean {F : V → V → ℝ} (h : ∀ y, Stable ρ D (fun x => F x y) ε) :
    Stable ρ D (fun x => μ.mean (F x)) ε := by
  intro σ hσ
  rw [σ.mean_comm μ F,ρ.mean_comm μ F]
  exact average_error fun y _ => h y _ hσ


end Sampling

end Subthree
