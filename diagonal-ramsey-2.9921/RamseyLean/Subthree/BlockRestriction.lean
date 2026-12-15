import Subthree.AssembleBlocks

/-! Identify a union of complete blocks with the product of the
original slot type and the selected block labels. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
namespace Tensor

variable {A B C D I : Type}

def firstSide (q : B ⊕ C ≃ A) (a : A) := ∃ b, q (.inl b) = a

lemma first_left (q : B ⊕ C ≃ A) (b : B) : firstSide q (q (.inl b)) := ⟨b,rfl⟩

lemma first_right (q : B ⊕ C ≃ A) (c : C) : ¬firstSide q (q (.inr c)) := by
  rintro ⟨b,h⟩
  cases q.injective h

lemma other_side (q : B ⊕ C ≃ A) (a : A) :
    ¬firstSide q a ↔ ∃ c, q (.inr c) = a := by
  constructor
  · intro h
    obtain ⟨b|c,rfl⟩ := q.surjective a
    · exact (h (first_left q b)).elim
    exact ⟨c,rfl⟩
  rintro ⟨c,rfl⟩
  exact first_right q c

lemma restriction (e : I × D ≃ A) (f : B → A) (hi : Function.Injective f) (l : D → Prop)
    (h : ∀ i d, l d ↔ ∃ b, f b = e (i,d)) :
    ∃ g : I × Pos l ≃ B, ∀ i d, f (g (i,d)) = e (i,d.val) := by
  choose v hv using fun t : I × Pos l => (h t.1 t.2.val).mp t.2.property
  have hinj : Function.Injective v := by
    rintro ⟨i,d⟩ ⟨j,u⟩ he
    have ht := e.injective ((hv _).symm.trans ((congrArg f he).trans (hv _)))
    have h₁ := congrArg Prod.fst ht
    have h₂ := congrArg Prod.snd ht
    exact Prod.ext h₁ (Subtype.ext h₂)
  have hsurj : Function.Surjective v := by
    intro b
    obtain ⟨⟨i,d⟩,hd⟩ := e.surjective (f b)
    let t : I × Pos l := (i,⟨d,(h i d).mpr ⟨b,hd.symm⟩⟩)
    exact ⟨t,hi ((hv t).trans hd)⟩
  exact ⟨Equiv.ofBijective v ⟨hinj,hsurj⟩,fun i d => hv (i,d)⟩

end Tensor
end Subthree.Frob
