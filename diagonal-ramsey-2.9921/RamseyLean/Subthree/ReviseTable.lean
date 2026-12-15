import Subthree.SingletonRow

/-! Changing one entry adds its tensor product with the complementary coefficient to each affected row. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

open Tensor Coupling Overlaps Observe Residual

variable {A W I J K : Type} [Fintype A] [DecidableEq A] [Fintype W] [Fintype I]
  [Nonempty I] [Fintype J] [Fintype K] {μ : Weights W} {t u v : W → Table A I}
  {Z : Matrix J (A → I) ℝ} {B C D S : Finset A} {R T : Finset (Finset A)}
  {a b c d H N L₀ : ℝ} {G F : ℕ → ℝ} {r : ℕ}

def revise (t : W → Table A I) (B : Finset A) (z : W → Vec (Key B I)) : W → Table A I :=
  fun i => Function.update (t i) B (t i B + z i)

variable {z : W → Vec (Key B I)}

omit [Fintype A] [Nonempty I] [Fintype I] [Fintype W] in
lemma revise_only (i : W) : Only B (revise t B z i) (t i) :=
  fun _ h => Function.update_of_ne h _ _

omit [Fintype A] [Nonempty I] [Fintype I] [Fintype W] in
lemma revise_at (t : W → Table A I) (z : W → Vec (Key B I)) (i : W) :
    revise t B z i B = t i B + z i := Function.update_self _ _ _

omit [Fintype I] [Fintype W] in
lemma revise_skip (hn : ¬ B ⊆ S) :
    oneRow (revise t B z) S = oneRow t S :=
  funext fun i => (revise_only i).skip hn

omit [Fintype I] [Fintype W] in
lemma revise_here (hb : B.Nonempty) :
    oneRow (revise t B z) B = fun i => oneRow t B i + z i := by
  funext i
  have h := (revise_only (z := z) (t := t) i).at_block hb
  rw [revise_at,add_sub_cancel_left] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

omit [Fintype I] [Fintype W] in
lemma revise_above (hb : B.Nonempty) (hs : B ⊆ S) :
    oneRow (revise t B z) S = fun i => oneRow t S i +
      Tensor.box (cutKeys hs I) (z i) (oneRow t (S \ B) i) := by
  funext i
  have h := (revise_only (z := z) (t := t) i).above hb hs
  rw [revise_at,add_sub_cancel_left,weave_box hs] at h
  exact h

end Slots

end Subthree.Frob
