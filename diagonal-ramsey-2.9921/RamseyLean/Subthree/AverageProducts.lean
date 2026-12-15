import Subthree.AverageOneDraw

/-! Products of bounded columns with a remaining row weight and a tuple test. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

variable {u : (Fin k → W) → ℝ} {z : V → ℝ}

def integrand (K : V → W → ℝ) (z : V → ℝ) (v : Fin k → W) (i : V) :=
  z i * ∏ l, K i (v l)

def observed (ν : Weights V) (μ : Weights W) (K : V → W → ℝ)
    (z : V → ℝ) (u : (Fin k → W) → ℝ) :=
  (draws k μ).mean (fun v => u v * ν.mean (integrand K z v))

def firstMean (μ : Weights W) (u : (Fin (k+1) → W) → ℝ) (v : Fin k → W) :=
  μ.mean fun w => u (Observe.cons w v)

omit [Fintype W] [Fintype V] in
lemma integrand_cons (K : V → W → ℝ) (z : V → ℝ) (v : Fin k → W) (w : W) (i : V) :
    integrand K z (Observe.cons w v) i = integrand K z v i * K i w := by
  rw [integrand,integrand,Observe.prod_cons,mul_assoc]

omit [Fintype W] [Fintype V] in
lemma Range.integrand (h : Range K M) (hz : ∀ i, |z i| ≤ L) (v : Fin k → W) (i : V) :
    |Averaging.integrand K z v i| ≤ L*M^k := by
  rw [Averaging.integrand,abs_mul,abs_prod]
  have hu := prod_le_prod₀ (s := univ) (fun l _ => (h i (v l)).1) (fun l _ => (h i (v l)).2)
  rw [prod_const,card_univ,Fintype.card_fin] at hu
  simp only [abs_of_nonneg (h i _).1]
  exact mul_le_mul (hz i) hu (prod_nonneg fun l _ => (h i (v l)).1)
    ((abs_nonneg _).trans (hz i))

end Averaging

end Subthree
