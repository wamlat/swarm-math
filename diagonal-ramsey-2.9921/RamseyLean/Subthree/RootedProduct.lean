import Subthree.RootedExpansion

/-! Outer products in the Hilbert space of tensor sequences. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells

def rep (z : Space (Cols I)) := Classical.choose (representative z)

lemma rep_eq (z : Space (Cols I)) : image (rep z) = z := Classical.choose_spec (representative z)

variable (e : ∀ i, I i × J i ≃ K i)

def join (u : Space (Cols I)) (v : Space (Cols J)) :=
  image (boxes e (rep u) (rep v))

lemma join_test (u : Space (Cols I)) (v : Space (Cols J))
    (x : Seq (Cols I)) (y : Seq (Cols J)) :
    ⟪join e u v,image (boxes e x y)⟫ = ⟪u,image x⟫ * ⟪v,image y⟫ := by
  rw [join,boxes_inner,rep_eq,rep_eq]

lemma join_inner (u w : Space (Cols I)) (v t : Space (Cols J)) :
    ⟪join e u v,join e w t⟫ = ⟪u,w⟫ * ⟪v,t⟫ := by
  unfold join
  rw [boxes_inner,rep_eq,rep_eq,rep_eq,rep_eq]

lemma join_image (x : Seq (Cols I)) (y : Seq (Cols J)) :
    join e (image x) (image y) = image (boxes e x y) := by
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  rw [inner_sub_left,inner_sub_right,join_inner,join_test,inner_sub_right,
    real_inner_comm (join e (image x) (image y)) (image (boxes e x y)),join_test,boxes_inner]
  ring

end Subthree.Frob.Tensor.Rooted
