import Subthree.SlotExchange

/-! Compute the inner product after moving an untouched block to the front. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
namespace Tensor

variable {A B C D P Q : Type}

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype I] in
lemma exchange_glue (p : B ⊕ C ≃ A) (u : D ⊕ P ≃ A) (q : B ⊕ Q ≃ P) (r : D ⊕ Q ≃ C)
    (h : ∀ b, p (.inl b) = u (.inr (q (.inl b))))
    (g : ∀ d, p (.inr (r (.inl d))) = u (.inl d))
    (f : ∀ z, p (.inr (r (.inr z))) = u (.inr (q (.inr z))))
    (x : D → I) (a : B → I) (z : Q → I) :
    glue u I (x,glue q I (a,z)) = glue p I (a,glue r I (x,z)) := by
  ext t
  obtain ⟨b|c,rfl⟩ := p.surjective t
  · rw [glue_left,h,glue_right,glue_left]
  obtain ⟨d|v,rfl⟩ := r.surjective c
  · rw [glue_right,glue_left,g,glue_left]
  rw [glue_right,glue_right,f,glue_right,glue_right]

omit [Fintype C] [DecidableEq C] in
lemma exchange_inner (p : B ⊕ C ≃ A) (u : D ⊕ P ≃ A) (q : B ⊕ Q ≃ P) (r : D ⊕ Q ≃ C)
    (h : ∀ b, p (.inl b) = u (.inr (q (.inl b))))
    (g : ∀ d, p (.inr (r (.inl d))) = u (.inl d))
    (f : ∀ z, p (.inr (r (.inr z))) = u (.inr (q (.inr z))))
    (X : Vec (D → I)) (Y : Vec (P → I)) (H : Vec (B → I)) (V : Vec (C → I)) :
    ⟪box (glue u I) X Y,box (glue p I) H V⟫ =
    ⟪X * (contract (glue q I) H Y)ᵀ, flat (glue r I) V⟫ := by
  rw [entries,← (glue u I).sum_comp,Fintype.sum_prod_type,inner_entries]
  refine sum_congr rfl fun x _ => ?_
  rw [← (glue q I).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [contract,Matrix.mul_apply,Fintype.sum_unique,Matrix.transpose_apply,
    flat,Matrix.of_apply,mul_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [box,vec,Matrix.of_apply,Equiv.symm_apply_apply]
  simp only [exchange_glue p u q r h g f,Equiv.symm_apply_apply]
  ring

end Tensor
end Subthree.Frob
