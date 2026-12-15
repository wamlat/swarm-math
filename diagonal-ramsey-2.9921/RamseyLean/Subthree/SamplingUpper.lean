import Subthree.SamplingMixture

/-! One-sided bounds valid under all density changes pass to empirical averages across all the blocks. -/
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

theorem block_upper (ht : ∀ u, Step L ρ D u (Q u))
    (hm : 0 < m) (hb : 0 < B) (hf : ∀ i v, |X i v| ≤ B)
    (hx : ∀ σ, Ent.Density σ ρ D → η.mean (fun i => hit (ε^2/2 < σ.mean (X i))) ≤ δ)
    (r : Fin k) :
    risk L η (fun v i => ε^2 < block (uniform hm) r v (X i)) ≤ fluctuation m B ε + δ := by
  let F := fun v i => forecast (uniform hm) Q r v (X i)
  let G := fun v i => block (uniform hm) r v (X i)
  apply (L.mean_mono fun v => η.mean_mono fun i =>
    fails_upper (ε := ε) (x := G v i) (y := F v i)).trans
  simp only [Weights.mean_add]
  apply add_le_add
  · rw [L.mean_comm η]
    exact η.mean_le fun i => block_tail ht hm (hf i) hb ε r
  rw [← L.mean_const δ]
  apply L.mean_except
  intro v hv
  simp only [F,forecast_eq]
  exact hx _ (forecast_density ht hv _ _)

theorem upper_risk (hp : Process L ρ D)
    (hm : 0 < m) (hb : 0 < B) (hf : ∀ i v, |X i v| ≤ B)
    (hx : ∀ σ, Ent.Density σ ρ D → η.mean (fun i => hit (ε^2/2 < σ.mean (X i))) ≤ δ) :
    risk L η (fun v i => ¬ ∀ r, block (uniform hm) r v (X i) ≤ ε^2) ≤
      k * (fluctuation m B ε + δ) := by
  unfold Process at hp
  choose Q hQ using hp
  have hh := risk_union (F := fun r v i => ε^2 < block (uniform hm) r v (X i))
    (P := fun v i => ¬ ∀ r, block (uniform hm) r v (X i) ≤ ε^2)
    (fun _ _ h => by simpa only [not_forall,not_le] using h)
    (block_upper hQ hm hb hf hx)
  simpa only [Fintype.card_fin] using hh


end Sampling

end Subthree
