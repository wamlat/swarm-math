import Subthree.RepeatedMean

/-! The factorial gain for arbitrary labelled arrays at every even
order. The right side is a moment over two independent rows. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

open Overlaps
variable {W : ℕ → Type} [∀ i, Fintype (W i)]
  (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i))
variable (X : ∀ i, W i → A → Vec (I i))

variable {μ X}

lemma gathered_square (h : HasMoments μ (tensors X)) (s : ℕ) :
    ‖image (gathered h s)‖^2 =
      limit (fun i => gramMoment (μ i) (tensors X i) (2*s)) := by
  symm
  exact limit_eq (((image_norm (gathered h s)).pow 2).congr'
    (Eventually.of_forall fun i => batch_square μ X s i))

lemma gathered_test (h : HasMoments μ (tensors X)) (a : A) (z : Seq (Slots A I))
    (s : ℕ) (p : Layout a (Fin (2*s))) :
    ⟪placed a z p,image (gathered h s)⟫ =
      limit (fun i => evaluation (μ i) (tensors X i) (z.val i) (2*s)) := by
  symm
  exact limit_eq ((image_inner (repeatOn (arrange a p) z) (gathered h s)).congr'
    (Eventually.of_forall fun i => batch_test μ X a s i p (z.val i)))

theorem Primitive.slot [Nonempty A] {z : Seq (Slots A I)}
    (hz : Primitive (image z)) (hu : ‖image z‖ = 1)
    (h : HasMoments μ (tensors X)) (s : ℕ) :
    ((2*s).factorial : ℝ) ^ (Fintype.card A - 1) * second μ (tensors X) z ^ (2*s) ≤
      limit (fun i => gramMoment (μ i) (tensors X i) (2*s)) := by
  have ht := hz.bessel (Classical.arbitrary A) hu (image (gathered h s)) _
    (gathered_test h _ z s)
  rw [gathered_square,Fintype.card_fin] at ht
  exact le_trans (mul_le_mul_of_nonneg_left
    (le_of_tendsto_of_tendsto' ((h.second_limit z).pow (2*s))
      ((h.evaluation z s).converges.pow 2) (fun i => evaluation_lower _ _ _ s)) (by positivity)) ht

end Tensor
end Subthree.Frob
