import Subthree.SamplingSymmetry

/-! Condition the exponential moment on the last selected draw. Every earlier centered term depends only on the past at that draw. -/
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

def differenceSum (τ : Fin k → (Fin k → V) → Weights V) (f : V → ℝ) (S : Finset (Fin k))
    (v : Fin k → V) := ∑ u ∈ S, (f (v u) - (τ u v).mean f)

lemma differenceSum_past (ht : ∀ u, Step π₀ ρ D u (τ u)) (hs : ∀ j ∈ S, j < u) (f : V → ℝ) :
    Past u (differenceSum τ f S) := by
  intro v w h
  apply sum_congr rfl
  intro j hj
  rw [h j (hs j hj),(ht j).past v w (fun a ha => h a (ha.trans (hs j hj)))]

lemma factor_step (ht : ∀ u, Step π₀ ρ D u (τ u)) (hs : ∀ j ∈ S, j < u)
    (hf : ∀ v, |f v| ≤ B) (t : ℝ) :
    π₀.mean (fun v => exp (t*differenceSum τ f (insert u S) v)) ≤
      exp (t^2*(2*B^2))*π₀.mean (fun v => exp (t*differenceSum τ f S v)) := by
  have hu : u ∉ S := fun h => lt_irrefl u (hs u h)
  let F := fun v x => exp (t*(f x - (τ u v).mean f))*exp (t*differenceSum τ f S v)
  have hp : Past u F := by
    intro v w h
    unfold F
    rw [(ht u).past v w h,differenceSum_past ht hs f v w h]
  have he (v) : exp (t*differenceSum τ f (insert u S) v) = F v (v u) := by
    simp only [F,differenceSum,sum_insert hu,mul_add,Real.exp_add]
  simp_rw [he]
  rw [(ht u).replace F hp,← Weights.mean_scale]
  apply π₀.mean_mono
  intro v
  unfold F
  rw [Weights.mean_right]
  exact mul_le_mul_of_nonneg_right (centered_exp _ hf t) (exp_pos _).le


end Sampling

end Subthree
