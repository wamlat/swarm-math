import Subthree.SamplingRareBlock

/-! Each conditional law tracks the target in mean square, so the average of the conditional means does too. -/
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

lemma forecast_energy (ht : ∀ u, Step L ρ D u (Q u))
    (hx : ∀ σ, Ent.Density σ ρ D → η.mean (fun i => (σ.mean (X i) - z i)^2) ≤ δ)
    (ω : Weights (Fin m)) (r : Fin k) (v : Fin (k*m) → V) (hv : 0 < L.mass v) :
    η.mean (fun i => (forecast ω Q r v (X i) - z i)^2) ≤ δ := by
  have hi (i) : (forecast ω Q r v (X i) - z i)^2 ≤
      ω.mean (fun x => ((Q (index r x) v).mean (X i) - z i)^2) := by
    rw [forecast,← ω.mean_const (z i),← Weights.mean_sub]
    simpa only [Weights.mean_const] using
      Mixed.sq_mean ω (fun x => (Q (index r x) v).mean (X i) - z i)
  apply (η.mean_mono hi).trans
  rw [η.mean_comm ω]
  exact ω.mean_le fun x => hx _ ((ht (index r x)).density _ hv)

lemma failure_point {x y z : ℝ} (he : 0 < ε) :
    hit (ε^2 < |x-z|) ≤ hit (ε^2/2 < |x-y|) + 4/ε^4 * (y-z)^2 := by
  by_cases hb : ε^2/2 < |x-y|
  · rw [hit_one hb]
    exact (hit_mem _).2.trans (le_add_of_nonneg_right (by positivity))
  rw [hit_zero hb,zero_add]
  by_cases hh : ε^2 < |x-z|
  · rw [hit_one hh,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    have hv : ε^2/2 ≤ |y-z| := by
      linarith only [le_of_not_gt hb,hh,abs_sub_le x y z]
    have hh' := pow_le_pow_left₀ (by positivity) hv 2
    rw [sq_abs] at hh'
    linarith only [hh']
  rw [hit_zero hh]
  positivity


end Sampling

end Subthree
