import Subthree.AverageTestDensity

/-! A violating rectangle produces an admissible tuple law with an explicitly large payoff. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

open ES
variable [DecidableEq W] [DecidableEq V] {A : Finset V} {B : Finset W}

variable {u : (Fin k → W) → ℝ} {τ : Weights (Fin k → W)}

def enlargement (ε M : ℝ) (n : ℕ) := 2^n * (ε/M)⁻¹

def tupleBound (ε M a : ℝ) (n k : ℕ) := log (max 1 ((enlargement ε M n)^k/a))

theorem violation (hr : Range K M) (hm : 1 ≤ M) (he : 0 < ε) (hd : 0 ≤ D)
    (hp : 0 < a) (hx : 0 ≤ d) (hn : M^2 < n*d^2)
    (hu : ∀ v, 0 ≤ u v ∧ u v ≤ 1)
    (hc : ∀ ρ : Weights W, (∀ w, ρ.mass w ≤ enlargement ε M n * μ.mass w) →
      a ≤ (draws k ρ).mean u)
    (h : D*(mass ν A*mass μ B) + 2*ε ≤ rect ν μ K A B) :
    ∃ τ : Weights (Fin k → W), Ent.Density τ (draws k μ) (tupleBound ε M a n k) ∧
      (∀ v, 0 < τ.mass v → 0 < u v) ∧
      (ε/M)*(D+ε)^k ≤ payoff ν τ K + k*M^k*d/a := by
  have hm' := zero_lt_one.trans_le hm
  obtain ⟨ρ,hρ,hs,hg⟩ := select_law hr hm' he hd hn h
  have hv := hc ρ hρ
  obtain ⟨τ,ht⟩ := Ent.densityLaw (draws k ρ) (f := u) (fun v => (hu v).1)
  refine ⟨τ,test_density hρ ht (fun v => (hu v).2) hp hv,test_support ht (hp.trans_le hv),?_⟩
  have hy := hs.product hx hr hm hu (add_nonneg hd he.le) hg ht
  exact combine ⟨mass_nn _ _,mass_le _ _⟩ hv hp (restrict_payoff hr ν A τ) (by positivity)
    (by positivity) (high_mass hr hm' he hd h).1 hy

end Averaging

end Subthree
