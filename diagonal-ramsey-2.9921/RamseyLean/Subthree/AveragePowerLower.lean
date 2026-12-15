import Subthree.AverageIterate

/-! Jensen's inequality gives the lower bound for the product after conditioning on a bounded tuple test. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

variable {u : (Fin k → W) → ℝ} {z : V → ℝ}

def products (K : V → W → ℝ) (v : Fin k → W) (i : V) := ∏ l, K i (v l)

def payoff (ν : Weights V) (σ : Weights (Fin k → W)) (K : V → W → ℝ) :=
  σ.mean fun v => ν.mean (products K v)

lemma Regular.product (h : Regular ν K μ ε) (he : 0 ≤ ε) (hr : Range K M) (hm : 1 ≤ M)
    (hu : ∀ v, 0 ≤ u v ∧ u v ≤ 1) (ha : 0 ≤ a) (hv : a ≤ ν.mean (profile K μ))
    {τ : Weights (Fin k → W)} (ht : Ent.DensityLaw (draws k μ) τ u) :
    (draws k μ).mean u * a^k ≤ (draws k μ).mean u * payoff ν τ K + k*M^k*ε := by
  have hl := (pow_le_pow_left₀ ha hv k).trans
    (Observe.mean_power ν (fun i => (hr.profile μ i).1) k)
  apply (mul_le_mul_of_nonneg_left hl ((draws k μ).mean_nonneg fun v => (hu v).1)).trans
  have ho := h.iterate he hr hm zero_le_one (z := fun _ => 1) (by simp) hu
  have hi (v : Fin k → W) : integrand K (fun _ => 1) v = products K v := by
    funext i
    simp [integrand,products]
  rw [observed] at ho
  simp only [hi,one_mul,mul_one] at ho
  rw [ht.test] at ho
  exact ho

end Averaging

end Subthree
