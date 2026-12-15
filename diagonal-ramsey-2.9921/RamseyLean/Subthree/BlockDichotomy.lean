import Subthree.BlockRestriction

/-! Given any split, some block crosses it or the two sides have
induced layouts and the product factors exactly. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
namespace Tensor

variable {A B C D I : Type}

def Crosses (e : I × D ≃ A) (q : B ⊕ C ≃ A) :=
  ∃ d, (∃ i, firstSide q (e (i,d))) ∧ (∃ i, ¬firstSide q (e (i,d)))

lemma intact (e : I × D ≃ A) (q : B ⊕ C ≃ A) (h : ¬ Crosses e q) :
    ∃ l : D → Prop, ∃ g : I × Pos l ≃ B, ∃ r : I × Neg l ≃ C,
      (∀ i d, q (.inl (g (i,d))) = e (i,d.val)) ∧
      (∀ i d, q (.inr (r (i,d))) = e (i,d.val)) := by
  let l d := ∃ i, firstSide q (e (i,d))
  have hf (i d) : l d ↔ firstSide q (e (i,d)) :=
    ⟨fun hl => by_contra fun hn => h ⟨d,hl,i,hn⟩, fun hi => ⟨i,hi⟩⟩
  obtain ⟨g,hg⟩ := restriction e (fun b => q (.inl b))
    (fun _ _ he => Sum.inl.inj (q.injective he)) l hf
  obtain ⟨r,hr⟩ := restriction e (fun c => q (.inr c))
    (fun _ _ he => Sum.inr.inj (q.injective he)) (fun d => ¬l d)
    (fun i d => (not_congr (hf i d)).trans (other_side q _))
  exact ⟨l,g,r,hg,hr⟩

lemma intact_product {V : Type} [Fintype D] (e : I × D ≃ A) (q : B ⊕ C ≃ A)
    (l : D → Prop) [DecidablePred l] (g : I × Pos l ≃ B) (r : I × Neg l ≃ C)
    (hg : ∀ i d, q (.inl (g (i,d))) = e (i,d.val))
    (hr : ∀ i d, q (.inr (r (i,d))) = e (i,d.val))
    (z : D → Vec (I → V)) :
    blocks e z = box (glue q V)
      (blocks g (fun d => z d.val)) (blocks r (fun d => z d.val)) := by
  ext t
  change (∏ d, z d (fun i => t (e (i,d))) ()) =
    (∏ d : Pos l, z d.val (fun i => t (q (.inl (g (i,d))))) ()) *
      ∏ d : Neg l, z d.val (fun i => t (q (.inr (r (i,d))))) ()
  simp only [hg,hr]
  exact (Fintype.prod_subtype_mul_prod_subtype l (fun d => z d (fun i => t (e (i,d))) ())).symm

end Tensor
end Subthree.Frob
