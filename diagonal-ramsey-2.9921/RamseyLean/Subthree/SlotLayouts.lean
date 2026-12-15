import Subthree.RepeatedPrimitive

/-! Fix the copies of one slot. All remaining slots can be
permuted independently. Distinct layouts always cross. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
namespace Tensor

variable {A B C D I : Type}

abbrev Layout (a : A) (C : Type) := Rest a → Equiv.Perm C

variable [DecidableEq A] (a : A)

def shifts (p : Layout a C) (b : A) : Equiv.Perm C :=
  if h : b = a then Equiv.refl C else p ⟨b,h⟩

def arrange (p : Layout a C) : A × C ≃ A × C := Equiv.prodCongrRight (shifts a p)

lemma agree (p q : Layout a C) (c : C) :
    ((arrange a q).symm (arrange a p (a,c))).2 = c := by
  change (shifts a q a).symm (shifts a p a c) = c
  simp [shifts]

lemma disagree (p q : Layout a C) (hne : p ≠ q) :
    ∃ b c, ((arrange a q).symm (arrange a p (b,c))).2 ≠ c := by
  by_contra! h
  apply hne
  funext b
  apply Equiv.ext
  intro c
  have hb : (shifts a q b).symm (shifts a p b c) = c := h b c
  have he := congrArg (shifts a q b) hb
  rw [Equiv.apply_symm_apply] at he
  simpa [shifts,b.property] using he

lemma layout_count [Fintype A] [Fintype C] [DecidableEq C] :
    Fintype.card (Layout a C) =
      (Fintype.card C).factorial ^ (Fintype.card A - 1) := by
  have ht : Fintype.card (Rest a) = Fintype.card A - 1 := by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun b => b = a)
  unfold Layout
  rw [Fintype.card_fun,Fintype.card_perm,ht]

end Tensor
end Subthree.Frob
