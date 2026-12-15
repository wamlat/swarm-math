import Subthree.CubicIdentity

/-! Collect the bounds needed for the induction over the order of the moment. -/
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

structure Regime (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i)) (n : ℕ → ℕ)
    (d b a c : ℝ) : Prop where
  grows : Tendsto n U atTop
  length : 0 < d
  prior : ∀ᶠ i in U, Prior (μ i) (x i) (n i) d b a c
  compact : Band.Compact μ x n

variable (h : Regime μ x n d b a c)
include h

lemma Regime.cost : 0 < b := h.prior.exists.choose_spec.cost

lemma Regime.moments : HasMoments μ x := by
  intro s
  refine ⟨Weighted.momentBound a c (2*s),?_⟩
  filter_upwards [h.prior] with i hp
  rw [← power_square,abs_of_nonneg (sq_nonneg _),power_square]
  exact higher_prior hp _

lemma Regime.diffuse : Diffuse μ x := by
  intro z
  have hs := (tendsto_natCast_atTop_atTop.comp h.grows).const_div_atTop b
  have hh := le_of_tendsto_of_tendsto (h.moments.second_limit z)
    (hs.mul ((image_norm z).pow 2)) (h.prior.mono fun i hi => by
      change (μ i).mean (fun w => ⟪z.val i,x i w⟫^2) ≤ b/(n i:ℝ)*‖z.val i‖^2
      simpa only [real_inner_comm (z.val i)] using hi.variance (z.val i))
  rw [zero_mul] at hh
  exact le_antisymm hh (h.moments.second_nonneg z)

end Retain

end Residual

end Subthree.Frob
