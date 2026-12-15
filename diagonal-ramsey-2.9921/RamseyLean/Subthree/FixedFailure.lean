import Subthree.FixedAlternative

/-! A failure of compactness forces one fixed positive interval with mass bounded below along the ultrafilter. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Band
variable {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (I i)]
  [∀ i, DecidableEq (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}

def Failure (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i)) (n : ℕ → ℕ) : Prop :=
  ∃ a b ξ : ℝ, 0 < a ∧ a < b ∧ 0 < ξ ∧
    ∀ᶠ i in U, ξ < (fixed (μ i) (x i) (n i) a b).mass

theorem fixed_failure (hn : ∀ᶠ i in U, 0 < n i) (hi : Intermediate μ x n)
    (hc : ¬ Compact μ x n) : Failure μ x n := by
  have hh : ¬ Vanishing μ x n := fun hf => hc (compact_of_fixed hn hi hf)
  simp only [Vanishing,not_forall] at hh
  obtain ⟨a,b,ha,hb,ξ,hξ,hh⟩ := hh
  refine ⟨a,b,ξ,ha,hb,hξ,?_⟩
  rw [← Ultrafilter.frequently_iff_eventually]
  simpa only [Filter.Frequently,not_lt] using hh

end Band

end Residual

end Subthree.Frob
