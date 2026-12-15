import Subthree.BlockDichotomy

/-! Pairings on the two sides of a split combine to a pairing on
the entire set of slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
namespace Tensor

variable {A B C D I : Type}

variable {V E : Type}

def fuse (q : B ⊕ C ≃ A) (g : I × D ≃ B) (r : I × E ≃ C) : I × (D ⊕ E) ≃ A :=
  (Equiv.prodSumDistrib I D E).trans ((Equiv.sumCongr g r).trans q)

lemma blocks_fuse [Fintype D] [Fintype E] (q : B ⊕ C ≃ A)
    (g : I × D ≃ B) (r : I × E ≃ C)
    (x : D → Vec (I → V)) (y : E → Vec (I → V)) :
    blocks (fuse q g r) (Sum.elim x y) =
      box (glue q V) (blocks g x) (blocks r y) := by
  ext t
  change (∏ d, (Sum.elim x y d) (fun i => t (fuse q g r (i,d))) ()) = _
  rw [Fintype.prod_sum_type]
  rfl

lemma blocks_word [Fintype I] [Fintype A] [Fintype D]
    (e : I × D ≃ A) (x : Vec V) :
    blocks e (fun _ => word (fun _ : I => x)) = word (fun _ : A => x) := by
  ext t
  change (∏ d, ∏ i, x (t (e (i,d))) ()) = ∏ a, x (t a) ()
  rw [← e.prod_comp,Fintype.prod_prod_type, Finset.prod_comm]

end Tensor
end Subthree.Frob
