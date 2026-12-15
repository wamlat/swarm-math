import Subthree.SingleSlotGram

/-! Singleton retention vanishes at every order for the whole weighted moment, without a pairing hypothesis. -/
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

lemma Regime.singleton_op (hb : Fintype.card B = 1) :
    ∀ᶠ i in U, Op (mat (side B) (mass (B ⊕ B) h.moments (Mask.unit W)) i) (b/(n i:ℝ)^1) := by
  filter_upwards [h.prior] with i hi
  rw [pow_one]
  intro _ _ Z
  exact single_slot hb hi Z

theorem Regime.singleton_rank (hb : Fintype.card B = 1) :
    Light n 1 g (mass A h.moments f) := by
  intro J _ X ht
  apply no_retention
  apply gram_transfer h.moments g f
  intro Q
  rw [right_comp,real_inner_comm,test_adjoint]
  have hs := ((ht.left X.flip).left Q).flip
  rw [thin_zero (side B) g _ _ hs h.cost.le (h.singleton_op hb),inner_zero_right]

theorem Regime.singletons (hs : Fintype.card B = 1 ∨ Fintype.card C = 1) :
    Light n 1 g (mass A h.moments f) := by
  intro J _ X hx
  rcases hs with hb|hc
  · exact h.singleton_rank g f hb X hx
  have ht : Light n 1 (reverse (reverse g)) (mass A h.moments f) :=
    Light.turn (h.singleton_rank (reverse g) f hc)
  rw [twice] at ht
  exact ht X hx

end Retain

end Residual

end Subthree.Frob
