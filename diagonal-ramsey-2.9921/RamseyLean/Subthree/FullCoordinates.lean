import Subthree.TwoBlockCost

/-! A block and its complement give independent coordinates for a full assignment. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

open Tensor Coupling Overlaps Observe

variable {I J K W V : Type} {x y : A → I}

variable [Fintype A] [Nonempty I]

def allKeys (A I : Type) [Fintype A] : (A → I) ≃ Key (univ : Finset A) I where
  toFun := pick univ
  invFun u a := u ⟨a,mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma outside_disjoint (S : Finset A) : Disjoint S Sᶜ :=
  disjoint_left.mpr fun _ h he => mem_compl.mp he h

lemma outside_union (S : Finset A) : S ∪ Sᶜ = univ := by
  ext i
  simp

def whole (S : Finset A) (I : Type) [Nonempty I] :
    Key S I × Key Sᶜ I ≃ (A → I) :=
  (joinKeys (outside_disjoint S) (outside_union S) I).trans (allKeys A I).symm

lemma whole_pick (S : Finset A) (x : A → I) :
    whole S I (pick S x,pick Sᶜ x) = x := by
  rw [whole,Equiv.trans_apply,join_pick]
  rfl

lemma whole_symm (S : Finset A) (x : A → I) :
    (whole S I).symm x = (pick S x,pick Sᶜ x) :=
  ((whole S I).eq_symm_apply.mpr (whole_pick S x)).symm

lemma whole_left (S : Finset A) (u : Key S I) (v : Key Sᶜ I) :
    pick S (whole S I (u,v)) = u := by
  have h := (whole S I).symm_apply_apply (u,v)
  rw [whole_symm] at h
  exact congrArg Prod.fst h

lemma whole_right (S : Finset A) (u : Key S I) (v : Key Sᶜ I) :
    pick Sᶜ (whole S I (u,v)) = v := by
  have h := (whole S I).symm_apply_apply (u,v)
  rw [whole_symm] at h
  exact congrArg Prod.snd h

end Slots

end Subthree.Frob
