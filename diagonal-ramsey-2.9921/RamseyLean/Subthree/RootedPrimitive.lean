import Subthree.RootedRenaming

/-! Invariance under relabelling and regrouping a product around a chosen slot. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

lemma rename_product (f : B ⊕ C ≃ A) (e : A ≃ D) (x : Seq (Slots B I)) (y : Seq (Slots C I)) :
    rename e (combine f x y) = combine (f.trans e) x y := by
  apply Ultra.Seq.ext
  intro i
  rfl

lemma rename_primitive (e : A ≃ B) {x : Seq (Slots A I)} (h : Primitive (image x)) :
    Primitive (image (rename e x)) := by
  intro D E _ _ _ _ _ _ f u v
  rw [rename_pair,rename_product]
  exact h _ _ _ _ _

def reassoc (f : D ⊕ E ≃ B) (e : B ⊕ C ≃ A) : D ⊕ (E ⊕ C) ≃ A :=
  (Equiv.sumAssoc D E C).symm.trans ((Equiv.sumCongr f (Equiv.refl C)).trans e)

lemma associate (f : D ⊕ E ≃ B) (e : B ⊕ C ≃ A) (x : Seq (Slots D I))
    (y : Seq (Slots E I)) (z : Seq (Slots C I)) :
    combine e (combine f x y) z = combine (reassoc f e) x (combine (Equiv.refl _) y z) := by
  apply Ultra.Seq.ext
  intro i
  ext t u
  cases u
  exact mul_assoc _ _ _

def flip (e : B ⊕ C ≃ A) := (Equiv.sumComm C B).trans e

lemma reverse_product (e : B ⊕ C ≃ A) (x : Seq (Slots B I)) (y : Seq (Slots C I)) :
    combine e x y = combine (flip e) y x := by
  apply Ultra.Seq.ext
  intro i
  ext t u
  cases u
  exact mul_comm _ _

end Subthree.Frob.Tensor.Rooted
