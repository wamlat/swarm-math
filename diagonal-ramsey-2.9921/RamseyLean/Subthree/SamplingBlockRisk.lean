import Subthree.SamplingForecast

/-! Combine conditional concentration with the mean-square prediction error for a single block. -/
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

def risk (L : Weights V) (η : Weights W) (P : V → W → Prop) :=
  L.mean fun v => η.mean fun i => hit (P v i)

lemma risk_nn (L : Weights V) (η : Weights W) (P : V → W → Prop) : 0 ≤ risk L η P :=
  L.mean_nonneg fun _ => η.mean_nonneg fun _ => (hit_mem _).1

theorem block_risk (ht : ∀ u, Step L ρ D u (Q u))
    (hm : 0 < m) (he : 0 < ε) (hb : 0 < B)
    (hf : ∀ i v, |X i v| ≤ B)
    (hx : ∀ σ, Ent.Density σ ρ D → η.mean (fun i => (σ.mean (X i) - z i)^2) ≤ δ)
    (r : Fin k) :
    risk L η (fun v i => ε^2 < |block (uniform hm) r v (X i) - z i|) ≤
      fluctuation m B ε + 4/ε^4 * δ := by
  let F := fun v i => forecast (uniform hm) Q r v (X i)
  let G := fun v i => block (uniform hm) r v (X i)
  apply (L.mean_mono fun v => η.mean_mono fun i =>
    failure_point (x := G v i) (y := F v i) (z := z i) he).trans
  simp only [Weights.mean_add,Weights.mean_scale]
  apply add_le_add
  · rw [L.mean_comm η]
    exact η.mean_le fun i => block_tail ht hm (hf i) hb ε r
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← L.mean_const δ]
  exact L.mean_except fun v hv => forecast_energy ht hx (uniform hm) r v hv


end Sampling

end Subthree
