import Subthree.ContractSum

/-! When both slots hit one copy, separate it with the possible reversal of its coordinates. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
namespace Tensor

variable {A B C D P Q : Type}

variable [Fintype C] [DecidableEq C] [Fintype Q] [DecidableEq Q]

omit [Fintype C] [Fintype Q] [DecidableEq Q] in
lemma within_copy (q : Bool ⊕ Q ≃ Bool × C) (c : C)
    (h : ∀ a, (q (.inl a)).2 = c) :
    ∃ e : Bool ≃ Bool, ∃ v : Q ≃ Bool × Rest c,
      (∀ a, q (.inl a) = (e a,c)) ∧
      ∀ t, q (.inr t) = ((v t).1,(v t).2.val) := by
  let f := fun a => (q (.inl a)).1
  have hi : Function.Injective f := by
    intro a b he
    exact Sum.inl.inj (q.injective (Prod.ext he ((h a).trans (h b).symm)))
  let e := Equiv.ofBijective f hi.bijective_of_finite
  have hf (a : Bool) : q (.inl a) = (e a,c) := Prod.ext rfl (h a)
  let p := (Equiv.sumCongr e (Equiv.refl _)).trans (isolate (Equiv.refl (Bool × C)) c)
  obtain ⟨v,hv⟩ := cancel_left p q (fun a => (hf a).symm)
  exact ⟨e,v,hf,fun t => (hv t).symm⟩

omit [Fintype I] [Fintype Q] [DecidableEq Q] in
lemma matched_split (q : Bool ⊕ Q ≃ Bool × C) (c : C)
    (e : Bool ≃ Bool) (v : Q ≃ Bool × Rest c)
    (he : ∀ a, q (.inl a) = (e a,c))
    (hv : ∀ t, q (.inr t) = ((v t).1,(v t).2.val))
    (x : Vec (Bool → I)) :
    copies (Equiv.refl (Bool × C)) x = box (glue q I)
      (pull (e.arrowCongr (Equiv.refl I)) x)
      (pull (v.arrowCongr (Equiv.refl I)) (copies (Equiv.refl (Bool × Rest c)) x)) := by
  rw [copies_split _ c]
  ext t
  change x (fun a => t (a,c)) () *
      copies (Equiv.refl (Bool × Rest c)) x (fun b => t (b.1,b.2.val)) () =
    x (fun a => t (q (.inl (e.symm a)))) () *
      copies (Equiv.refl (Bool × Rest c)) x (fun b => t (q (.inr (v.symm b)))) ()
  simp only [he,hv,Equiv.apply_symm_apply]

end Tensor
end Subthree.Frob
