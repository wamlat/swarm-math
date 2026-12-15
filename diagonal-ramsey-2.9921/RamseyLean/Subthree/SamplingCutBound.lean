import Subthree.WitnessRemaining

/-! Uniform weighted row and column tests that retain the square root of the exceptional row mass. -/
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

def Cut (η : Weights W) (ν : Weights Y) (L X : W → Y → ℝ) (b : ℝ) :=
  ∀ {p : W → ℝ} {f : W → ℝ} {g : Y → ℝ} {a d : ℝ},
    Pattern.UnitTest p → 0 ≤ a → 0 ≤ d → (∀ i, |f i| ≤ a * p i) → (∀ y, |g y| ≤ d) →
      |value η ν (weight L f g) X| ≤ a*d*b*√(η.mean p)

lemma cut_one (hp : Pietsch.Control η ν γ L b) :
    Cut η ν L (fun _ _ => 1) b := by
  intro p f g a d hh ha hd hf hg
  have h₁ : Weighted.energy η f ≤ a^2 * η.mean p := by
    rw [← Weights.mean_scale]
    apply η.mean_mono
    intro i
    have h := pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
    rw [sq_abs,mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by rw [pow_two]; exact mul_le_of_le_one_right (hh i).1 (hh i).2) (sq_nonneg _))
  have h₂ : Weighted.energy γ g ≤ d^2 :=
    γ.mean_le fun y => sq_le_sq.mpr ((hg y).trans (le_abs_self _))
  have he : value η ν (weight L f g) (fun _ _ => 1) =
      η.mean (fun i => f i * Ent.action ν L g i) := by
    apply Ent.eq_mean
    intro i _
    rw [Ent.action,← Weights.mean_scale]
    exact Ent.eq_mean _ fun y _ => by unfold weight; ring
  have hn := η.mean_nonneg fun i => (hh i).1
  have hb := hp.pos
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hn]
  apply (Variation.cs η f _).trans
  apply (mul_le_mul h₁ ((hp.test g).trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)))
    (Weighted.energy_nn _ _) (by positivity)).trans_eq
  ring


end Sampling

end Subthree
