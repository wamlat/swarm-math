import Subthree.RootedRenameRelation

/-! Projection onto the primitive subspace commutes with slot equivalences. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable {u v : Space (Slots A I)} {u' v' : Space (Slots B I)} {e : A ≃ B}

lemma prim_unique (h : Primitive v)
    (ht : ∀ w : Space (Slots A I), Primitive w → ⟪v,w⟫ = ⟪u,w⟫) : v = prim A I u := by
  have hp := primitive_iff.mpr h
  have hq := primitive_iff.mpr (prim_member u)
  have hd := primitive_iff.mp ((primitiveSpace A I).sub_mem hp hq)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,ht _ hd,prim_test u hd,sub_self]

theorem Renames.prim (h : Renames e u u') :
    Renames e (Rooted.prim A I u) (Rooted.prim B I u') := by
  obtain ⟨x,hx⟩ := representative (Rooted.prim A I u)
  have hx' : Primitive (image x) := hx.symm ▸ prim_member u
  have he : image (rename e x) = Rooted.prim B I u' := by
    apply prim_unique (rename_primitive e hx')
    intro w hw
    obtain ⟨y,rfl⟩ := representative w
    rw [rename_pair,hx,prim_test _ (rename_primitive e.symm hw),h y]
  intro y
  rw [← he,rename_pair,hx]

end Subthree.Frob.Tensor.Rooted
