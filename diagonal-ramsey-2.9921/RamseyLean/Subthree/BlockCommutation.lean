import Subthree.BlockAction

/-! Block updates commute, and two updates on the same block add their parameters. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

lemma grow_add (B : Finset A) (a b : ℝ) (f : Finset A → ℝ) :
    grow B (a+b) f = grow B a (grow B b f) := by
  funext S
  by_cases hb : B.Nonempty ∧ B ⊆ S
  · obtain ⟨i,hi⟩ := hb.1
    have hn : ¬ B ⊆ S \ B := fun h => (mem_sdiff.mp (h hi)).2 hi
    simp only [grow,ite_eq_left hb,hn,and_false,ite_false,add_zero]
    ring
  · simp only [grow,ite_eq_right hb,add_zero]

lemma grow_comm (B C : Finset A) (a b : ℝ) (f : Finset A → ℝ) :
    grow B a (grow C b f) = grow C b (grow B a f) := by
  funext S
  by_cases hb : B.Nonempty ∧ B ⊆ S
  · by_cases hc : C.Nonempty ∧ C ⊆ S
    · simp only [grow,subset_sdiff,hc.1,hb.1,hc.2,hb.2,
        true_and,disjoint_comm (a := C) (b := B),remove_comm S C B]
      split_ifs <;> ring
    · have hn : ¬ (C.Nonempty ∧ C ⊆ S \ B) := fun h => hc ⟨h.1,h.2.trans sdiff_subset⟩
      simp only [grow,ite_eq_right hc,ite_eq_right hn,add_zero]
  · have hn : ¬ (B.Nonempty ∧ B ⊆ S \ C) := fun h => hb ⟨h.1,h.2.trans sdiff_subset⟩
    simp only [grow,ite_eq_right hb,ite_eq_right hn,add_zero]

end Slots

end Subthree.Frob
