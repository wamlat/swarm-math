import Subthree.ExpansionDistinct

/-! Average the exact expansion jointly over paths, rows and columns. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

variable {W Y : Type} [Fintype W] [Fintype Y]
  {η : Weights W} {ν : Weights Y} {A : W → Y → ℝ} {T : V → W → Y → ℝ}
  {law : Weights (Fin (k*m) → V)} {r s : Fin k}

variable {L X : W → Y → ℝ} {p f : W → ℝ} {g : Y → ℝ}
  {γ : Weights Y} {w : V → W → ℝ} {H : V → Y → ℝ} {B C : ℝ}

variable {F G : V → W → Y → ℝ} {x : V → W → Y → Fin k → ℝ} {P : Y → Prop}

lemma integrated_expansion (μ : Weights V) (η : Weights W) (ν : Weights Y)
    (x : V → W → Y → Fin k → ℝ) (P : Y → Prop)
    (h : ∀ v i y, G v i y = F v i y * hit (P y)) :
    μ.mean (fun v => value η ν (F v) (fun i y => Expansion.full univ (x v i y))) =
    μ.mean (fun v => value η ν (F v) (fun _ _ => 1)) +
    (∑ r, μ.mean (fun v => value η ν (F v) (fun i y => x v i y r))) +
    (∑ r, ∑ t ∈ univ.erase r,
      μ.mean (fun v => value η ν (G v) (fun i y => x v i y r*x v i y t))) * (1/2) +
    μ.mean (fun v => value η ν (F v) (fun i y => Expansion.rest univ (x v i y) (P y))) := by
  have hx (v i y) := Expansion.weighted univ (x v i y) (P y) _ _ (h v i y)
  unfold value
  simp only [hx,Weights.mean_add,Labels.mean_fin,Weights.mean_right]


end Sampling

end Subthree
