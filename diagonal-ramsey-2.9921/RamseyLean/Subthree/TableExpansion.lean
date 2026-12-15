import Subthree.SlotTables

/-! Adding block tables gives the tensor recurrence, including all interactions across nontrivial cuts. -/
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

variable {r t u v : Table A I}

omit [Fintype A] [DecidableEq A] [Nonempty I] in
lemma atCoord_add (t u : Table A I) (x : A → I) :
    atCoord (t+u) x = atCoord t x + atCoord u x := rfl

omit [Fintype A] [DecidableEq A] [Nonempty I] in
lemma atCoord_zero (x : A → I) : atCoord (0 : Table A I) x = 0 := rfl

lemma expand_zero (hs : S.Nonempty) : expand (0 : Table A I) S = 0 := by
  apply vec_ext
  intro x
  rw [expand_pick,atCoord_zero,series,coeff_zero _ hs]
  rfl

lemma expand_next (hs : S.Nonempty) (t u : Table A I) :
    expand (t+u) S = expand u S + expand t S +
      ∑ B ∈ cuts S, weave S B (expand t B) (expand u (S \ B)) := by
  apply vec_ext
  intro x
  rw [expand_pick,atCoord_add,series,coeff_next hs]
  simp only [Matrix.add_apply,Matrix.sum_apply,expand_pick,series]
  congr 1
  apply sum_congr rfl
  intro B hb
  rw [weave_pick (cut_sub hb),expand_pick,expand_pick]
  rfl

lemma expand_congr (he : ∀ B ⊆ S, t B = u B) : expand t S = expand u S := by
  apply vec_ext
  intro x
  rw [expand_pick,expand_pick]
  apply series_local
  intro B hb
  rw [atCoord,atCoord,he B hb]

end Slots

end Subthree.Frob
