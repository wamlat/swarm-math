import Subthree.WickPartialRemove

/-! The singleton and pair recurrences for any prescribed ordering of the remaining slots. -/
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

def rest (e : D ⊕ B ≃ A) (j : B) := e (.inr j)

lemma slice_single (hc : ∀ i j, c i j = c j i) (e : Unit ⊕ B ≃ A) {i : A}
    (hi : e (.inl ()) = i) :
    slice x c i i = x i * shifted (restrictSlot x (rest e)) (restrictPair c (rest e)) := by
  subst i
  rw [← slice_congr e hc (x := restrictSlot x e) (c := restrictPair c e)
    (fun _ => rfl) (fun _ _ => rfl)]
  have h := slice_orbit (X := restrictSlot x e) (C := restrictPair c e)
    (fun _ _ => hc _ _) sole () (fun _ => .inl rfl)
  rw [sole_weight] at h
  exact h

lemma slice_pair (hc : ∀ i j, c i j = c j i) (e : Bool ⊕ B ≃ A) {i j : A}
    (hi : e (.inl true) = i) (hj : e (.inl false) = j) :
    slice x c i j = c i j * shifted (restrictSlot x (rest e)) (restrictPair c (rest e)) := by
  subst i j
  rw [← slice_congr e hc (x := restrictSlot x e) (c := restrictPair c e)
    (fun _ => rfl) (fun _ _ => rfl)]
  have h := slice_orbit (X := restrictSlot x e) (C := restrictPair c e)
    (fun _ _ => hc _ _) swapBoth true (by decide)
  rw [swap_weight (c := restrictPair (restrictPair c e) Sum.inl) (fun _ _ => hc _ _)] at h
  exact h

end Chaos

end Subthree.Frob.Residual.Retain
