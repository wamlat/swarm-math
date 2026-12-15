import Subthree.SlotRegions

/-! Crossing a labelled block uses only its flattening across
the induced split. No bound is needed on the number of coordinates. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
namespace Tensor

variable {A B C D I : Type}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype I]

lemma slot_test (e : B ⊕ C ≃ A) (p : A → Prop) [DecidablePred p]
    (a : Vec (B → I)) (b : Vec (C → I)) (y : Vec (A → I))
    (hy : Factors p y) {c : ℝ} (hc : 0 ≤ c)
    (ha : Op (flat (splitBy (pl e p) I) a) c) :
    |⟪box (glue e I) a b,y⟫| ≤ c * (‖b‖ * ‖y‖) := by
  obtain ⟨u,v,h,hu,hv⟩ := hy
  rw [← flat_norm (splitBy (pr e p) I) b]
  refine factor_test (regions e p I) _ _ _ _ ?_ u v h ?_ ?_ hc ha
  · intro i j k l
    simp only [box,vec,Matrix.of_apply,regions,Equiv.trans_apply,
      Equiv.symm_apply_apply,Equiv.prodCongr_apply,Prod.map_apply]
    rfl
  · exact fun i k j l j' l' => hu _ _ (regions_true e p i k j l j' l')
  exact fun j l i k i' k' => hv _ _ (regions_false e p j l i k i' k')

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype I] in
lemma split_simple (e : B ⊕ C ≃ A) (f : A → I → ℝ) (z : A → I) :
    (∏ a, f a (z a)) = (∏ b, f (e (.inl b)) (z (e (.inl b)))) *
      ∏ c, f (e (.inr c)) (z (e (.inr c))) := by
  rw [← e.prod_comp, Fintype.prod_sum_type]

end Tensor
end Subthree.Frob
