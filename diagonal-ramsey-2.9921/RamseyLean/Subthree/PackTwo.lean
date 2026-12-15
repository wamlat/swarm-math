import Subthree.JoinLists

/-! Put two lists on disjoint sets of coordinates. Restricting the
combined list to either original set costs at most one in operator norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq J]
  {μ : Weights W} {n k m : ℕ} {C D : ℝ}

omit [Fintype W] in
lemma extract (A : Matrix W J ℝ) (B : Matrix W I ℝ) (u v : I ↪ J)
    (h : ∀ w l, A w (u l) = B w l) :
    ∃ R : Matrix J J ℝ, Op R 1 ∧ A*R = B*slot v := by
  have ha : A*(slot u)ᵀ = B := by
    ext w l
    simp [Matrix.mul_apply,slot,h]
  refine ⟨(slot u)ᵀ*slot v,?_,?_⟩
  · intro L _ X
    simpa only [mul_one] using Op.trans (Op.transpose (slot_bound u) zero_le_one)
      zero_le_one (slot_bound v) X
  rw [← Matrix.mul_assoc,ha]

def Recovers (A B : Matrix W J ℝ) :=
  ∃ R : Matrix J J ℝ, Op R 1 ∧ A*R = B

theorem Form.pack {A B : Matrix W J ℝ} (ha : Form μ A n k C) (hb : Form μ B n m D)
    (hs : (k+m)*n^2 ≤ Fintype.card J) :
    ∃ T : Matrix W J ℝ, Form μ T n (k+m) (2*(C+D)) ∧ Recovers T A ∧ Recovers T B := by
  obtain ⟨I,_,u,f,hf,rfl⟩ := ha
  obtain ⟨K,_,v,g,hg,rfl⟩ := hb
  have ht := join_family hf hg
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (ht.size.trans hs)
  refine ⟨_,⟨I ⊕ K,inferInstance,e,_,ht,rfl⟩,?_,?_⟩
  · apply extract _ _ (Function.Embedding.inl.trans e) u
    intro w l
    exact read e _ w (Sum.inl l)
  apply extract _ _ (Function.Embedding.inr.trans e) v
  intro w l
  exact read e _ w (Sum.inr l)

end Padded
end Subthree.Frob
