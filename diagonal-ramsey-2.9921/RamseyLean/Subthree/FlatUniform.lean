import Subthree.FlatMoment

/-! Uniform vanishing after scaling by the power, for all subprojections and any fixed truncation length. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Flat
variable {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (I i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}

theorem Subspaces.uniform_fourth (S : Subspaces μ x n) {d b a C B ρ : ℝ}
    (hx : ∀ᶠ i in U, Prior (μ i) (x i) (n i) d b a C) (hb : 0 < B) (hp : 0 < ρ) :
    ∀ᶠ i in U, ∀ Q : Matrix (I i) (I i) ℝ, S.proj i * Q = Q → IsProj Q →
      (n i:ℝ)*gramMoment (μ i) (truncate (x i) Q B) 4 ≤ ρ := by
  filter_upwards [S.good,hx,(fourthCost_limit S.small B b).eventually (ge_mem_nhds hp)]
    with i hs hi hh Q hQ hq
  exact (hs.fourth hi (S.pos i) hb (truncation hQ hq hb.le _)).trans hh

end Flat

end Residual

end Subthree.Frob
