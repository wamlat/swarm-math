import Subthree.PureSlots

/-! Arrange independent copies of a tensor in disjoint labelled
blocks. Scalar products factor without choosing an ordering of slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
namespace Tensor

variable {A B C D I : Type}

def unpack (e : A × C ≃ B) (I : Type) : (B → I) ≃ (C → A → I) :=
  ((e.symm.trans (Equiv.prodComm A C)).arrowCongr (Equiv.refl I)).trans
    (Equiv.curry C A I)

lemma unpack_apply (e : A × C ≃ B) (t : B → I) (c : C) (a : A) :
    unpack e I t c a = t (e (a,c)) := rfl

def copies [Fintype C] (e : A × C ≃ B) (z : Vec (A → I)) : Vec (B → I) :=
  vec fun t => ∏ c, z (fun a => t (e (a,c))) ()

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype I]

lemma copies_inner (e : A × C ≃ B) (z y : Vec (A → I)) :
    ⟪copies e z,copies e y⟫ = ⟪z,y⟫ ^ Fintype.card C := by
  rw [← word_power (A := C),entries,entries,← (unpack e I).sum_comp]
  rfl

lemma copies_norm (e : A × C ≃ B) (z : Vec (A → I)) :
    ‖copies e z‖ = ‖z‖ ^ Fintype.card C := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),← real_inner_self_eq_norm_sq,
    copies_inner,real_inner_self_eq_norm_sq,pow_right_comm]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype I] in
lemma copies_word (e : A × C ≃ B) (x : A → Vec I) (y : B → Vec I)
    (h : ∀ a c, y (e (a,c)) = x a) :
    copies e (word x) = word y := by
  ext t
  change (∏ c, ∏ a, x a (t (e (a,c))) ()) = ∏ b, y b (t b) ()
  rw [← e.prod_comp, Fintype.prod_prod_type, Finset.prod_comm]
  simp only [h]

lemma copies_test (e : A × C ≃ B) (z : Vec (A → I)) (x : A → Vec I)
    (y : B → Vec I) (h : ∀ a c, y (e (a,c)) = x a) :
    ⟪copies e z,word y⟫ = ⟪z,word x⟫ ^ Fintype.card C := by
  rw [← copies_word e x y h, copies_inner]

end Tensor
end Subthree.Frob
