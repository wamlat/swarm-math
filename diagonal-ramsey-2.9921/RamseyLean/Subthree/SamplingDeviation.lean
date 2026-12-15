import Subthree.WitnessRowLog

/-! Split the mean-square product error into the small-factor range and three types of exceptional events. -/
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

lemma deviation {G S P Q : Prop} {X H E r : ℝ}
    (hX : |X-1| ≤ E)
    (hs : G → S → |X-1| ≤ H)
    (hc : G → S → P → Q → |X-1| ≤ r) :
    (hit G * X-1)^2 ≤
      r^2 + hit (¬ G) + H^2*(hit (¬ P)+hit (¬ Q)) + E^2*hit (¬ S) := by
  have h₁ := sq_nonneg r
  have h₂ := (hit_mem (¬ G)).1
  have h₃ := (hit_mem (¬ P)).1
  have h₄ := (hit_mem (¬ Q)).1
  have h₅ := mul_nonneg (sq_nonneg H) (add_nonneg h₃ h₄)
  have h₆ := mul_nonneg (sq_nonneg E) (hit_mem (¬ S)).1
  by_cases hg : G
  · rw [hit_one hg,one_mul]
    by_cases hz : S
    · by_cases he : P ∧ Q
      · have ht := sq_le_sq.mpr ((hc hg hz he.1 he.2).trans (le_abs_self _))
        linarith only [ht,h₂,h₅,h₆]
      have ht := sq_le_sq.mpr ((hs hg hz).trans (le_abs_self _))
      have hl : 1 ≤ hit (¬ P)+hit (¬ Q) := by
        by_cases hp : P
        · rw [hit_one (show ¬ Q from fun h => he ⟨hp,h⟩)]
          exact le_add_of_nonneg_left h₃
        rw [hit_one hp]
        exact le_add_of_nonneg_right h₄
      linarith only [ht,h₁,h₂,h₆,le_mul_of_one_le_right (sq_nonneg H) hl]
    rw [hit_one hz,mul_one]
    linarith only [sq_le_sq.mpr (hX.trans (le_abs_self _)),h₁,h₂,h₅]
  rw [hit_zero hg,zero_mul,hit_one hg]
  linarith only [h₁,h₅,h₆]


end Sampling

end Subthree
