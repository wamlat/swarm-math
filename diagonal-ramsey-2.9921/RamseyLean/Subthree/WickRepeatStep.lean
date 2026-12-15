import Subthree.WickBlockDistance

/-! Removing a single pair bounds the difference by the variation of that pair and the change of the remaining product. -/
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

lemma repeated_empty [IsEmpty D] (e : Bool × D ≃ A) (v z : Seq (Slots Bool I)) :
    repeatOn e v = repeatOn e z := by
  apply Ultra.Seq.ext
  intro i
  ext t
  change Tensor.copies e (v.val i) t () = Tensor.copies e (z.val i) t ()
  simp [Tensor.copies,Tensor.vec]

lemma repeated_step (e : Bool × D ≃ A) (d : D) (v z : Seq (Slots Bool I)) :
    let r := Equiv.refl (Bool × Rest d)
    ‖Ultra.image (repeatOn e v) - Ultra.image (repeatOn e z)‖ ≤
      ‖Ultra.image v - Ultra.image z‖ * ‖Ultra.image v‖ ^ Fintype.card (Rest d) +
      ‖Ultra.image z‖ * ‖Ultra.image (repeatOn r v) - Ultra.image (repeatOn r z)‖ := by
  intro r
  rw [repeat_split e d v,repeat_split e d z]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Ultra.image
    (combine (isolate e d) z (repeatOn r v))) _).trans_eq
  rw [combine_left,combine_right,repeat_norm]


end Wick

end Subthree.Frob
