import Subthree.RootedPrimitive

/-! The two sides of a split have canonical names as subtypes of the slot set. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

def side (e : B ⊕ C ≃ A) (a : A) := ∃ b, e (.inl b) = a

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] in
lemma outside (e : B ⊕ C ≃ A) (c : C) : ¬side e (e (.inr c)) := by
  rintro ⟨b,h⟩
  cases e.injective h

def left (e : B ⊕ C ≃ A) : B ≃ Pos (side e) :=
  Equiv.ofBijective (fun b => ⟨e (.inl b),b,rfl⟩) (by
    constructor
    · intro b b' h
      exact Sum.inl.inj (e.injective (congrArg Subtype.val h))
    rintro ⟨a,b,h⟩
    exact ⟨b,Subtype.ext h⟩)

def right (e : B ⊕ C ≃ A) : C ≃ Tensor.Neg (side e) :=
  Equiv.ofBijective (fun c => ⟨e (.inr c),outside e c⟩) (by
    constructor
    · intro c c' h
      exact Sum.inr.inj (e.injective (congrArg Subtype.val h))
    rintro ⟨a,h⟩
    obtain ⟨b,rfl⟩ := e.surjective a
    cases b with
    | inl b => exact (h ⟨_,rfl⟩).elim
    | inr c => exact ⟨c,rfl⟩)

lemma canonical (e : B ⊕ C ≃ A) (x : Seq (Slots B I)) (y : Seq (Slots C I)) :
    combine e x y = combine (Equiv.sumCompl (side e)) (rename (left e) x) (rename (right e) y) := by
  apply Ultra.Seq.ext
  intro i
  rfl

end Subthree.Frob.Tensor.Rooted
