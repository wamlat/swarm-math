import Subthree.FullCoordinates

/-! Moving one block out of a group only reindexes the remaining coordinates. -/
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

lemma rest_disjoint (he : B ∪ C = S) : Disjoint Sᶜ C := by
  apply disjoint_left.mpr
  intro i hi hc
  exact mem_compl.mp hi ((union_subset_iff.mp he.le).2 hc)

lemma rest_union (hd : Disjoint B C) (he : B ∪ C = S) : Sᶜ ∪ C = Bᶜ := by
  subst S
  ext a
  have hh : a ∈ B → a ∉ C := fun ha => disjoint_left.mp hd ha
  simp only [mem_union,mem_compl]
  tauto

lemma join_parts (hd : Disjoint B C) (he : B ∪ C = S) (u : Key B I) (v : Key C I)
    (w : Key Sᶜ I) :
    whole S I (joinKeys hd he I (u,v),w) =
      whole B I (u,joinKeys (rest_disjoint he) (rest_union hd he) I (w,v)) := by
  let x := whole S I (joinKeys hd he I (u,v),w)
  have hx : pick S x = joinKeys hd he I (u,v) := whole_left _ _ _
  have hw : pick Sᶜ x = w := whole_right _ _ _
  have hz : (pick B x,pick C x) = (u,v) :=
    (joinKeys hd he I).injective ((join_pick hd he x).trans hx)
  obtain ⟨hu,hv⟩ := Prod.mk.inj hz
  have hy := join_pick (rest_disjoint he) (rest_union hd he) x
  rw [hw,hv] at hy
  rw [hy]
  exact (whole_pick B x).symm.trans (by rw [hu])

omit [Fintype A] in
lemma join_flip (hd : Disjoint B C) (he : B ∪ C = S) :
    flipKey (joinKeys hd he I) = joinKeys hd.symm ((union_comm C B).trans he) I := by
  apply Equiv.ext
  rintro ⟨v,u⟩
  obtain ⟨q,hq⟩ := (separate_bijective (I := I) hd he).2 (u,v)
  obtain ⟨x,rfl⟩ := pick_surj S q
  rw [separate_pick he] at hq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
  change joinKeys hd he I (pick B x,pick C x) = _
  rw [join_pick,join_pick]

end Slots

end Subthree.Frob
