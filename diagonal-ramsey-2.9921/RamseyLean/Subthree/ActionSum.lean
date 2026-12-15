import Subthree.BlockCommutation

/-! Adding tables of block values composes their actions. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

lemma act_grow (P : Finset (Finset A)) (β f : Finset A → ℝ) (B : Finset A) (a : ℝ) :
    act β P (grow B a f) = grow B a (act β P f) := by
  induction P using Finset.induction_on with
  | empty => rw [act_empty,act_empty]
  | @insert C P hc ih => rw [act_insert hc,act_insert hc,ih,grow_comm C B]

lemma act_add (P : Finset (Finset A)) (β γ f : Finset A → ℝ) :
    act (β+γ) P f = act β P (act γ P f) := by
  induction P using Finset.induction_on with
  | empty => simp only [act_empty]
  | @insert B P hb ih =>
    rw [act_insert hb,act_insert hb β,act_insert hb γ,Pi.add_apply,ih,grow_add,act_grow]

lemma act_zero (P : Finset (Finset A)) (f : Finset A → ℝ) : act 0 P f = f := by
  induction P using Finset.induction_on with
  | empty => exact act_empty _ _
  | @insert B P hb ih =>
    rw [act_insert hb,ih]
    funext S
    simp [grow]

lemma act_congr (h : ∀ B ∈ P, β B = γ B) (f : Finset A → ℝ) :
    act β P f = act γ P f := by
  induction P using Finset.induction_on with
  | empty => rw [act_empty,act_empty]
  | @insert C P hc ih =>
    rw [act_insert hc,act_insert hc,h C (mem_insert_self _ _),
      ih (fun B hb => h B (mem_insert_of_mem hb))]

end Slots

end Subthree.Frob
