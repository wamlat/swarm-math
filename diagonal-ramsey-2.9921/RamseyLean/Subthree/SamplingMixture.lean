import Subthree.WitnessGoodColumns

/-! The average prediction is a single mixture of the successive laws, with the same density bound. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

variable {f : V → ℝ} {B h : ℝ}
  {τ : Fin k → (Fin k → V) → Weights V} {S : Finset (Fin k)}

variable {W : Type} [Fintype W] {η : Weights W}
  {L : Weights (Fin (k*m) → V)} {Q : Fin (k*m) → (Fin (k*m) → V) → Weights V}
  {X : W → V → ℝ} {z : W → ℝ} {δ : ℝ}

def forecastLaw (ω : Weights (Fin m)) (Q : Fin (k*m) → (Fin (k*m) → V) → Weights V)
    (r : Fin k) (v : Fin (k*m) → V) :=
  Observe.mix ω fun x => Q (index r x) v

lemma forecast_eq (ω : Weights (Fin m)) (Q : Fin (k*m) → (Fin (k*m) → V) → Weights V)
    (r : Fin k) (v : Fin (k*m) → V) (f : V → ℝ) :
    forecast ω Q r v f = (forecastLaw ω Q r v).mean f := by
  simp only [forecast,forecastLaw,Observe.mix,Weights.mean,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

lemma forecast_density (ht : ∀ u, Step L ρ D u (Q u)) {v : Fin (k*m) → V}
    (hv : 0 < L.mass v) (ω : Weights (Fin m)) (r : Fin k) :
    Ent.Density (forecastLaw ω Q r v) ρ D := by
  have h (x : Fin m) := (ht (index r x)).density _ hv
  have hn : Nonempty (Fin m) := by
    by_contra! he
    have he' := ω.total
    simp at he'
  obtain ⟨x⟩ := hn
  exact ⟨(h x).nn,fun y => ω.mean_le fun b => (h b).bound y⟩

lemma fails_upper {x y : ℝ} :
    hit (ε^2 < x) ≤ hit (ε^2/2 < |x-y|) + hit (ε^2/2 < y) := by
  by_cases h : ε^2 < x
  · rw [hit_one h]
    rcases le_or_gt y (ε^2/2) with hy|hy
    · rw [hit_one (show ε^2/2 < |x-y| by linarith only [h,hy,le_abs_self (x-y)])]
      exact le_add_of_nonneg_right (hit_mem _).1
    rw [hit_one hy]
    exact le_add_of_nonneg_left (hit_mem _).1
  rw [hit_zero h]
  exact add_nonneg (hit_mem _).1 (hit_mem _).1


end Sampling

end Subthree
