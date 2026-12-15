import Subthree.SlotSplit

/-! Refine both sides of a split using a second labelling. The first
and third regions determine its positive coordinates. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
namespace Tensor

variable {A B C D I : Type}

abbrev Pos (p : A → Prop) := {a // p a}
abbrev Neg (p : A → Prop) := {a // ¬p a}

def splitBy (p : A → Prop) [DecidablePred p] (I : Type) :
    (Pos p → I) × (Neg p → I) ≃ (A → I) :=
  glue (Equiv.sumCompl p) I

lemma split_true (p : A → Prop) [DecidablePred p]
    (i : Pos p → I) (j : Neg p → I) (a : A) (ha : p a) :
    splitBy p I (i,j) a = i ⟨a,ha⟩ :=
  glue_left (Equiv.sumCompl p) i j ⟨a,ha⟩

lemma split_false (p : A → Prop) [DecidablePred p]
    (i : Pos p → I) (j : Neg p → I) (a : A) (ha : ¬p a) :
    splitBy p I (i,j) a = j ⟨a,ha⟩ :=
  glue_right (Equiv.sumCompl p) i j ⟨a,ha⟩

abbrev pl (e : B ⊕ C ≃ A) (p : A → Prop) := fun b => p (e (.inl b))
abbrev pr (e : B ⊕ C ≃ A) (p : A → Prop) := fun c => p (e (.inr c))

variable (e : B ⊕ C ≃ A) (p : A → Prop) [DecidablePred p]

def regions (I : Type) :=
  (Equiv.prodCongr (splitBy (pl e p) I) (splitBy (pr e p) I)).trans (glue e I)

lemma regions_true (i k j l j' l') (a : A) (ha : p a) :
    regions e p I ((i,j),(k,l)) a = regions e p I ((i,j'),(k,l')) a := by
  obtain ⟨b|c,rfl⟩ := e.surjective a
  · simp only [regions, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, glue_left]
    rw [split_true (pl e p) _ _ _ ha, split_true (pl e p) _ _ _ ha]
  simp only [regions, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, glue_right]
  rw [split_true (pr e p) _ _ _ ha, split_true (pr e p) _ _ _ ha]

lemma regions_false (j l i k i' k') (a : A) (ha : ¬p a) :
    regions e p I ((i,j),(k,l)) a = regions e p I ((i',j),(k',l)) a := by
  obtain ⟨b|c,rfl⟩ := e.surjective a
  · simp only [regions, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, glue_left]
    rw [split_false (pl e p) _ _ _ ha, split_false (pl e p) _ _ _ ha]
  simp only [regions, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, glue_right]
  rw [split_false (pr e p) _ _ _ ha, split_false (pr e p) _ _ _ ha]

end Tensor
end Subthree.Frob
