import Subthree.SlotCoordinates

/-! The coordinates of a disjoint union are a product of the coordinates of its two parts. -/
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

variable [Nonempty I]

def separate (B C S : Finset A) (u : Key S I) : Key B I × Key C I :=
  (pick B (extendKey S u),pick C (extendKey S u))

lemma separate_pick (he : B ∪ C = S) (x : A → I) :
    separate B C S (pick S x) = (pick B x,pick C x) := by
  have hh := union_subset_iff.mp he.le
  exact Prod.ext (pick_sub (pick_extend _ _) hh.1) (pick_sub (pick_extend _ _) hh.2)

lemma separate_bijective (hd : Disjoint B C) (he : B ∪ C = S) :
    Function.Bijective (separate B C S (I := I)) := by
  constructor
  · intro u v h
    obtain ⟨x,rfl⟩ := pick_surj S u
    obtain ⟨y,rfl⟩ := pick_surj S v
    rw [separate_pick he,separate_pick he,Prod.mk.injEq] at h
    apply pick_eq.mpr
    intro a ha
    rcases mem_union.mp (he.symm ▸ ha : a ∈ B ∪ C) with hb|hc
    · exact pick_eq.mp h.1 a hb
    · exact pick_eq.mp h.2 a hc
  · rintro ⟨u,v⟩
    refine ⟨pick S (splice B u (extendKey C v)),?_⟩
    rw [separate_pick he,pick_splice,disjoint_splice hd,pick_extend]

def joinKeys (hd : Disjoint B C) (he : B ∪ C = S) (I : Type) [Nonempty I] :
    Key B I × Key C I ≃ Key S I :=
  (Equiv.ofBijective (separate B C S) (separate_bijective hd he)).symm

lemma join_pick (hd : Disjoint B C) (he : B ∪ C = S) (x : A → I) :
    joinKeys hd he I (pick B x,pick C x) = pick S x := by
  apply (joinKeys hd he I).eq_symm_apply.mp
  exact (separate_pick he x).symm

end Slots

end Subthree.Frob
