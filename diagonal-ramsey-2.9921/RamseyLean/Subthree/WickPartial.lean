import Subthree.RunInvisible

/-! Encode a choice of marked slots and a perfect matching of the rest by a single involution. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Wick
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B D K I J S T : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype K]
  [Fintype I] [Fintype J] [Fintype S] [Fintype T] [DecidableEq A] [DecidableEq B]
  [DecidableEq D] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {c d : A → A → ℝ}
variable {x : A → ℝ} {y : B → ℝ} {v : B → B → ℝ}

abbrev PartialMatching (A : Type) := {f : A → A // Function.Involutive f}

def closePairs (t : A → Bool) (m : Matching (Fiber t false)) (a : A) :=
  if h : t a = false then (m.val ⟨a,h⟩).val else a

omit [DecidableEq A] in
lemma closed (t : A → Bool) (m : Matching (Fiber t false)) (a : Fiber t false) :
    closePairs t m a.val = (m.val a).val := dite_eq_left a.property

omit [DecidableEq A] in
lemma close_twice (t : A → Bool) (m : Matching (Fiber t false)) :
    Function.Involutive (closePairs t m) := by
  intro a
  by_cases h : t a = false
  · change closePairs t m (closePairs t m (⟨a,h⟩ : Fiber t false).val) = a
    rw [closed,closed,partner_twice]
  simp [closePairs,h]

lemma close_marks (t : A → Bool) (m : Matching (Fiber t false)) (a : A) :
    decide (closePairs t m a = a) = t a := by
  by_cases h : t a = false
  · have hn : closePairs t m a ≠ a := by
      rw [closePairs,dite_eq_left h]
      exact fun he => partner_ne m (⟨a,h⟩ : Fiber t false) (Subtype.ext he)
    simp [hn,h]
  simp [closePairs,h]

end Chaos

end Subthree.Frob.Residual.Retain
