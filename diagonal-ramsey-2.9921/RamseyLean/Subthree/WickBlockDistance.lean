import Subthree.WickSymmetry

/-! The norm of a one-factor change in a pair product factors exactly in the limiting Hilbert space. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}
variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {h : HasMoments μ x}
  {v z : Seq (Slots Bool I)} {M c : ℝ}
open Cells

lemma combine_left (q : B ⊕ D ≃ A) (u v : Seq (Slots B I)) (y : Seq (Slots D I)) :
    ‖Ultra.image (combine q u y) - Ultra.image (combine q v y)‖ =
      ‖Ultra.image u - Ultra.image v‖ * ‖Ultra.image y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),mul_pow,norm_sub_sq_real,norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq (Ultra.image (combine q v y))]
  simp only [combine_inner]
  simp only [real_inner_self_eq_norm_sq]
  ring

lemma combine_right (q : B ⊕ D ≃ A) (u : Seq (Slots B I)) (y z : Seq (Slots D I)) :
    ‖Ultra.image (combine q u y) - Ultra.image (combine q u z)‖ =
      ‖Ultra.image u‖ * ‖Ultra.image y - Ultra.image z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),mul_pow,norm_sub_sq_real,norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq (Ultra.image (combine q u z))]
  simp only [combine_inner]
  simp only [real_inner_self_eq_norm_sq]
  ring


end Wick

end Subthree.Frob
