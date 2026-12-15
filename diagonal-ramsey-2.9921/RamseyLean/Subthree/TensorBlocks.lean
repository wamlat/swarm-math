import Subthree.SingletonVanish

/-! Place a possibly different vector on each disjoint equal-sized
block. Products and restrictions retain their labels. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
namespace Tensor

variable {A B C D I : Type}

def blocks [Fintype C] (e : A × C ≃ B) (z : C → Vec (A → I)) : Vec (B → I) :=
  pull (unpack e I) (word z)

variable [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
lemma blocks_apply (e : A × C ≃ B) (z : C → Vec (A → I)) (t : B → I) :
    blocks e z t () = ∏ c, z c (fun a => t (e (a,c))) () := rfl

lemma blocks_split (e : A × C ≃ B) (c : C) (z : C → Vec (A → I)) :
    blocks e z = box (glue (isolate e c) I) (z c)
      (blocks (Equiv.refl (A × Rest c)) (fun d => z d.val)) := by
  ext t
  exact Fintype.prod_eq_mul_prod_subtype_ne (fun d => z d (fun a => t (e (a,d))) ()) c

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype I]

lemma blocks_inner (e : A × C ≃ B) (z y : C → Vec (A → I)) :
    ⟪blocks e z,blocks e y⟫ = ∏ c, ⟪z c,y c⟫ := by
  rw [blocks,blocks,pull_inner,word_inner]

lemma blocks_norm (e : A × C ≃ B) (z : C → Vec (A → I)) :
    ‖blocks e z‖ = ∏ c, ‖z c‖ := by rw [blocks,pull_norm,word_norm]

end Tensor
end Subthree.Frob
