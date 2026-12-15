import Subthree.FitAvailable

/-! For fixed thresholds, the flatness and length requirements hold on a common set of indices. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Localize
variable {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (I i)]
  [∀ i, DecidableEq (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}

  {y : ∀ i, W i → Vec (J i)} {r D B M d b a C q ξ ε η δ τ K₁ : ℝ}

theorem flat_ready (S : Flat.Subspaces μ x n) (hn : Tendsto n U atTop)
    (hd : 0 < D) (hξ : 0 < ξ) (hr : 0 < r) (hδ : 0 < δ) (ht : 0 < τ)
    (B b : ℝ) :
    ∀ᶠ i in U, Flat.Good (μ i) (x i) (n i) (S.level i) (S.level i) (S.proj i) ∧
      S.level i ≤ reserve D ξ/2 ∧ 2 ≤ r*(n i:ℝ) ∧
      Flat.fourthCost (S.level i) B b ≤ flatTolerance r D δ τ := by
  have hlim : Tendsto (fun i => (n i:ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [S.good,S.small.eventually (ge_mem_nhds (half_pos (reserve_pos hd hξ))),
    hlim.eventually (eventually_ge_atTop (2/r)),
    (Flat.fourthCost_limit S.small B b).eventually
      (ge_mem_nhds (flatTolerance_pos hr hd hδ ht))] with i hg hu hi he
  exact ⟨hg,hu,(div_le_iff₀' hr).mp hi,he⟩


end Localize

end Residual

end Subthree.Frob
