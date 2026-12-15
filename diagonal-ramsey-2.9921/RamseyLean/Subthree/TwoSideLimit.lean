import Subthree.PowerBudget

/-! The covariance on two slots is orthogonal to every tested primitive tensor in the stated budget. -/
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

variable (h : Regime μ x n d b a c) (g : B ⊕ C ≃ A) (z : Seq (Slots A I)) (f : Mask W)

theorem two_side_limit [Nonempty C] (hz : Primitive (image z))
    (ha : Fintype.card B = 2) (X : Test (Arr C I) (Arr B I)) (hb : Budget n X) :
    ⟪image (mass (B ⊕ B) h.moments (Mask.unit W)),image (applyRight g (side B) z X)⟫ = 0 := by
  have : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨L,hL,hx⟩ := hb
  apply successive_limits (M := ‖image z‖)
  intro ε he
  obtain ⟨δ,hd,ht⟩ := h.compact L hL _ (sq_pos_of_pos he)
  refine ⟨Weighted.momentBound a c 4/δ,?_⟩
  intro q hq
  have hu : ∀ᶠ i in U, Op (mat g z i) q :=
    weak_of_orthogonal (I := Arr B I) (J := Arr C I) (K := Arr A I)
      (fun i => glue g (I i)) z (hz B C g) q hq
  apply le_of_tendsto_of_tendsto (mat_pair (side B) _ _).abs
    (((image_norm z).const_mul ε).add_const _)
  filter_upwards [h.prior,hx,X.bound,ht,hu] with i hp hi ho hr hs
  rw [applied,← mat_norm g z i]
  exact slots_test ha hr hd he hs hq.le ho hi (higher_prior hp 4)

theorem two_side_rank [Nonempty C] (hz : Decomp h z f)
    (ha : Fintype.card B = 2) (X : Test (Arr C I) J) (hb : Budget n X) :
    Tendsto (fun i => ‖mat g z i * X.val i‖) U (𝓝 0) := by
  apply rank_criterion h g z f hz X (by rw [ha]; exact hb.thin h.grows)
  exact fun Q => two_side_limit h g z hz.prim ha _ ((hb.left X.flip).left Q)

end Retain

end Residual

end Subthree.Frob
