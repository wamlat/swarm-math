import Subthree.DisjointCoordinates

/-! Put two tensors on the two sides of a cut, keeping the original slot labels. -/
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

def weave (S B : Finset A) (u : Vec (Key B I)) (v : Vec (Key (S \ B) I)) :
    Vec (Key S I) :=
  Tensor.vec fun q => u (pick B (extendKey S q)) () * v (pick (S \ B) (extendKey S q)) ()

lemma weave_pick (hb : B ⊆ S) (u : Vec (Key B I)) (v : Vec (Key (S \ B) I)) (x : A → I) :
    weave S B u v (pick S x) () = u (pick B x) () * v (pick (S \ B) x) () := by
  simp only [weave,Tensor.vec,Matrix.of_apply,pick_sub (pick_extend S (pick S x)) hb,
    pick_sub (pick_extend S (pick S x)) (sdiff_subset : S \ B ⊆ S)]

lemma cut_disjoint (S B : Finset A) : Disjoint B (S \ B) :=
  disjoint_left.mpr fun _ hi h => (mem_sdiff.mp h).2 hi

def cutKeys (h : B ⊆ S) (I : Type) [Nonempty I] :
    Key B I × Key (S \ B) I ≃ Key S I :=
  joinKeys (cut_disjoint S B) (Finset.union_sdiff_of_subset h) I

lemma weave_box (hb : B ⊆ S) (u : Vec (Key B I)) (v : Vec (Key (S \ B) I)) :
    weave S B u v = Tensor.box (cutKeys hb I) u v := rfl

end Slots

end Subthree.Frob
