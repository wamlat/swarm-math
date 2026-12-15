import Subthree.SlotEstimates

/-! A three-block product may be regrouped to isolate the newly added row. -/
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

lemma rotated_sub (hb : B ⊆ S) (hc : C ⊆ S \ B) : B ⊆ S \ C :=
  subset_sdiff.mpr ⟨hb,(subset_sdiff.mp hc).2.symm⟩

lemma rotated_cut (hb : B ∈ cuts S) (hc : C ∈ cuts (S \ B)) : B ∈ cuts (S \ C) := by
  have hn := cut_left (cut_right hc)
  rw [remove_comm] at hn
  exact mem_cuts.mpr ⟨cut_left hb,rotated_sub (cut_sub hb) (cut_sub hc),
    sdiff_nonempty.mp hn⟩

lemma rotate (hb : B ⊆ S) (hc : C ⊆ S \ B)
    (v : Vec (Key B I)) (u : Vec (Key C I)) (w : Table A I) :
    weave S B v (weave (S \ B) C u (w ((S \ B) \ C))) =
      weave S C u (weave (S \ C) B v (w ((S \ C) \ B))) := by
  apply vec_ext
  intro x
  rw [weave_pick hb,weave_pick hc,weave_pick (hc.trans sdiff_subset),
    weave_pick (rotated_sub hb hc),remove_comm,mul_left_comm]

end Slots

end Subthree.Frob
