import Subthree.AveragePerturbation

/-! Applying stability in both directions bounds the square of every centered column correlation. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

def interaction (K : V → W → ℝ) (μ : Weights W) (f : W → ℝ) (i : V) :=
  μ.mean fun w => f w*K i w

lemma Regular.shift (h : Regular ν K μ ε) (hf : ∀ w, |f w| ≤ 1) (hz : μ.mean f = 0) :
    (ν.mean fun i => (profile K μ i + interaction K μ f i)^2) ≤ energy ν K μ + ε^2 := by
  obtain ⟨σ,hs,he⟩ := perturb μ hf hz
  have ht := h σ hs
  unfold energy profile at ht
  simp only [he] at ht
  exact ht

lemma Regular.square (h : Regular ν K μ ε) (hf : ∀ w, |f w| ≤ 1) (hz : μ.mean f = 0) :
    (ν.mean fun i => (interaction K μ f i)^2) ≤ ε^2 := by
  have hp := h.shift hf hz
  have hn := h.shift (f := fun w => -f w) (fun w => by rw [abs_neg]; exact hf w)
    (by simp only [Weights.mean,mul_neg,sum_neg_distrib]; simp only [Weights.mean] at hz; rw [hz,neg_zero])
  have hneg (i : V) : interaction K μ (fun w => -f w) i = -interaction K μ f i := by
    simp only [interaction,Weights.mean,neg_mul,mul_neg,sum_neg_distrib]
  simp only [hneg] at hn
  have ht := add_le_add hp hn
  rw [← Weights.mean_add] at ht
  have he (a b : ℝ) : (a + b)^2 + (a + -b)^2 = 2*a^2 + 2*b^2 := by ring
  simp only [he,Weights.mean_add,Weights.mean_scale,energy] at ht
  linarith only [ht]

end Averaging

end Subthree
