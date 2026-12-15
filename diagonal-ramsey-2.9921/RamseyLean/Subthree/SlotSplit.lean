import Subthree.CrossingFactors

/-! Splits of labelled slots and the coordinate equivalences they
induce. Products can be recognized by dependence on disjoint sets. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
namespace Tensor

variable {A B C D I : Type}

def glue (e : B ⊕ C ≃ A) (I : Type) : (B → I) × (C → I) ≃ (A → I) :=
  (Equiv.sumArrowEquivProdArrow B C I).symm.trans (e.arrowCongr (Equiv.refl I))

lemma restrict_pair (e : B ⊕ C ≃ A) (f : A → I) :
    (glue e I).symm f =
      (fun b => f (e (.inl b)), fun c => f (e (.inr c))) := rfl

lemma glue_left (e : B ⊕ C ≃ A) (x : B → I) (y : C → I) (b : B) :
    glue e I (x,y) (e (.inl b)) = x b := by
  exact congrFun (congrArg Prod.fst ((glue e I).symm_apply_apply (x,y))) b

lemma glue_right (e : B ⊕ C ≃ A) (x : B → I) (y : C → I) (c : C) :
    glue e I (x,y) (e (.inr c)) = y c := by
  exact congrFun (congrArg Prod.snd ((glue e I).symm_apply_apply (x,y))) c

def Factors (p : A → Prop) (z : Vec (A → I)) : Prop :=
  ∃ u v : (A → I) → ℝ, (∀ t, z t () = u t * v t) ∧
    (∀ t s, (∀ a, p a → t a = s a) → u t = u s) ∧
    (∀ t s, (∀ a, ¬ p a → t a = s a) → v t = v s)

lemma box_factors (p : A → Prop) (e : B ⊕ C ≃ A)
    (h : ∀ b, p (e (.inl b))) (g : ∀ c, ¬ p (e (.inr c)))
    (x : Vec (B → I)) (y : Vec (C → I)) :
    Factors p (box (glue e I) x y) := by
  refine ⟨fun t => x (fun b => t (e (.inl b))) (),
    fun t => y (fun c => t (e (.inr c))) (),fun _ => rfl,?_,?_⟩
  · intro t s ht
    exact congrArg (fun r => x r ()) (funext fun b => ht _ (h b))
  intro t s ht
  exact congrArg (fun r => y r ()) (funext fun c => ht _ (g c))

end Tensor
end Subthree.Frob
