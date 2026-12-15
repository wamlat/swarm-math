import Subthree.RootedSides

/-! Orthogonality to all rooted primitive blocks forces orthogonality to the full product space. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

def Misses (a : A) (z : Space (Slots A I)) :=
  ∀ p : A → Prop, p a → ∀ (x : Seq (Slots (Pos p) I)) (y : Seq (Slots (Tensor.Neg p) I)),
    Primitive (image x) → ⟪z,image (combine (Equiv.sumCompl p) x y)⟫ = 0

variable {a : A} {z : Space (Slots A I)}

lemma Misses.test (h : Misses a z) (e : B ⊕ C ≃ A) (he : side e a)
    (x : Seq (Slots B I)) (y : Seq (Slots C I)) (hx : Primitive (image x)) :
    ⟪z,image (combine e x y)⟫ = 0 := by
  rw [canonical]
  exact h _ he _ _ (rename_primitive _ hx)

def Perp (a : A) (z : Space (Slots A I)) (n : ℕ) :=
  ∀ (B C : Type) [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (e : B ⊕ C ≃ A), Fintype.card B ≤ n → side e a →
    ∀ (x : Seq (Slots B I)) (y : Seq (Slots C I)), ⟪z,image (combine e x y)⟫ = 0

lemma Perp.primitive {n : ℕ} (ih : Perp a z n) (e : B ⊕ C ≃ A)
    (hc : Fintype.card B ≤ n+1) (he : side e a) (y : Seq (Slots C I)) :
    Primitive ((attachRight e y).lift.adjoint z) := by
  intro D E _ _ _ _ _ _ f u v
  rw [ContinuousLinearMap.adjoint_inner_left,attach_right]
  have hd := Fintype.card_pos (α := D)
  have ht := Fintype.card_pos (α := E)
  have hf := Fintype.card_congr f
  rw [Fintype.card_sum] at hf
  obtain ⟨b,rfl⟩ := he
  obtain ⟨r,rfl⟩ := f.surjective b
  cases r with
  | inl d =>
    rw [associate]
    exact ih _ _ _ (by omega) ⟨d,rfl⟩ _ _
  | inr t =>
    rw [reverse_product f,associate]
    exact ih _ _ _ (by omega) ⟨t,rfl⟩ _ _

end Subthree.Frob.Tensor.Rooted
