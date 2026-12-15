import Subthree.WickPartialRename

/-! Separate the contributions by the partner of one fixed slot, allowing the slot itself. -/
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

def slice (x : A → ℝ) (c : A → A → ℝ) (a b : A) :=
  ∑ f : PartialMatching A, if f.val a = b then partialWeight x c f else 0

lemma shifted_slice (hc : ∀ i j, c i j = c j i) (a : A) :
    shifted x c = ∑ b, slice x c a b := by
  rw [shifted_sum hc]
  unfold slice
  rw [sum_comm]
  simp

theorem slice_congr (e : A ≃ B) (hv : ∀ i j, v i j = v j i)
    (hx : ∀ i, x i = y (e i)) (hc : ∀ i j, c i j = v (e i) (e j)) (a b : A) :
    slice x c a b = slice y v (e a) (e b) := by
  rw [slice,slice,← (renameEquiv e).sum_comp]
  apply sum_congr rfl
  intro f _
  have he (i : A) : e (f.val i) = (renameEquiv e f).val (e i) := by
    simp [renameEquiv,rename]
  simp only [← he,e.injective.eq_iff,partial_congr e hv hx hc he]

end Chaos

end Subthree.Frob.Residual.Retain
