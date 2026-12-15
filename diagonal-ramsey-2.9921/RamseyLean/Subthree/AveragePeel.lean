import Subthree.AverageProducts

/-! Peeling one pivot from a weighted tuple average while preserving its auxiliary test. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

variable {u : (Fin k → W) → ℝ} {z : V → ℝ}

variable {u : (Fin (k+1) → W) → ℝ}

lemma first_range (μ : Weights W) (hu : ∀ v, 0 ≤ u v ∧ u v ≤ 1) (v : Fin k → W) :
    0 ≤ firstMean μ u v ∧ firstMean μ u v ≤ 1 :=
  ⟨μ.mean_nonneg fun _ => (hu _).1,μ.mean_le fun _ => (hu _).2⟩

omit [Fintype V] in
lemma integrand_next (K : V → W → ℝ) (μ : Weights W) (z : V → ℝ) (v : Fin k → W) (i : V) :
    integrand K (fun i => z i * profile K μ i) v i =
      integrand K z v i * profile K μ i := by
  unfold integrand
  ring

lemma Regular.peel (h : Regular ν K μ ε) (he : 0 ≤ ε) (hr : Range K M) (hm : 0 ≤ M)
    (hl : 0 ≤ L) (hz : ∀ i, |z i| ≤ L) (hu : ∀ v, 0 ≤ u v ∧ u v ≤ 1) :
    observed ν μ K (fun i => z i * profile K μ i) (firstMean μ u) ≤
      observed ν μ K z u + L*M^k*ε := by
  rw [observed,observed,Coupling.draws_cons_mean,
    ← (draws k μ).mean_const (L*M^k*ε),← Weights.mean_add]
  apply Weights.mean_mono
  intro v
  have ht := h.one_draw he (g := fun w => u (Observe.cons w v)) (fun _ => hu _)
    (by positivity : 0 ≤ L*M^k) (hr.integrand hz v)
  simpa only [firstMean,funext (integrand_next K μ z v),
    fun w => funext (integrand_cons K z v w)] using ht

end Averaging

end Subthree
