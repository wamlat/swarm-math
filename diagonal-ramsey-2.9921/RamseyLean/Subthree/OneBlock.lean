import Subthree.SlotCopies

/-! Isolate any one of the repeated blocks, including the case
when it is the only one. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
namespace Tensor

variable {A B C D I : Type}

abbrev Rest (c : C) := {d : C // d ≠ c}

variable [DecidableEq C]

def singleIndex (c : C) : Unit ⊕ Rest c ≃ C where
  toFun := Sum.elim (fun _ => c) Subtype.val
  invFun d := if h : d = c then .inl () else .inr ⟨d,h⟩
  left_inv := by
    rintro (⟨⟩|⟨d,h⟩)
    · simp
    simp [h]
  right_inv := by
    intro d
    by_cases h : d = c <;> simp [h]

def isolate (e : A × C ≃ B) (c : C) : A ⊕ (A × Rest c) ≃ B :=
  (Equiv.sumCongr (Equiv.prodUnique A Unit).symm (Equiv.refl _)).trans
    ((Equiv.prodSumDistrib A Unit (Rest c)).symm.trans
      ((Equiv.prodCongr (Equiv.refl A) (singleIndex c)).trans e))

lemma isolate_left (e : A × C ≃ B) (c : C) (a : A) :
    isolate e c (.inl a) = e (a,c) := rfl

lemma isolate_right (e : A × C ≃ B) (c : C) (a : A) (d : Rest c) :
    isolate e c (.inr (a,d)) = e (a,d.val) := rfl

variable [Fintype C]

lemma copies_split (e : A × C ≃ B) (c : C) (z : Vec (A → I)) :
    copies e z = box (glue (isolate e c) I) z (copies (Equiv.refl (A × Rest c)) z) := by
  ext t
  exact Fintype.prod_eq_mul_prod_subtype_ne (fun d => z (fun a => t (e (a,d))) ()) c

lemma copies_factors (e : A × C ≃ B) (c : C) (z : Vec (A → I)) :
    Factors (fun b => (e.symm b).2 = c) (copies e z) := by
  rw [copies_split e c]
  apply box_factors
  · intro a
    simp [isolate_left]
  rintro ⟨a,d⟩
  simpa only [isolate_right,Equiv.symm_apply_apply] using d.property

end Tensor
end Subthree.Frob
