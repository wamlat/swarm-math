import Subthree.CubicLimit

/-! Order three vanishes in the entire tensor space, even before projection to its primitive part. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Retain
variable {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (I i)]
  [∀ i, DecidableEq (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

variable (h : Regime μ x n d b a c)
include h

theorem Regime.cubic_zero (ha : Fintype.card A = 3) (f : Mask W) :
    image (mass A h.moments f) = 0 := by
  apply norm_eq_zero.mp
  apply tendsto_nhds_unique (image_norm _)
  exact (h.cubic_limit f).congr' (Eventually.of_forall fun i => (cube_norm ha _ _ _).symm)

theorem Regime.third : NoPrimitive μ x 3 := by
  intro A _ _ ha hb z _
  apply ((h.moments.rows A).zero_iff z).mpr
  intro f
  change ⟪image z,image (mass A h.moments f)⟫ = 0
  rw [h.cubic_zero (le_antisymm hb ha) f,inner_zero_right]

theorem Regime.through_three [Nonempty A] (ha : Fintype.card A ≤ 3) :
    Captured h.moments A := pairings h.moments h.diffuse h.third Fintype.card_pos ha

end Retain

end Residual

end Subthree.Frob
