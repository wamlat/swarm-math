import Subthree.ChaosMarkedPiece

/-! Uniform finite expansion from a bound on the Frobenius norm of the reference covariance. -/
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

def degrees (t : A → Bool) := Fintype.card (Fiber t true)

def cost (A : Type) [Fintype A] [DecidableEq A] (C : ℝ) :=
  ∑ t : A → Bool, gaussianSize (Fiber t false) C

lemma marked_component {P : Matrix K K ℝ} {C : ℝ} (h : ‖pairTensor P‖ ≤ C) (t : A → Bool) :
    Component (degrees t) (cost A C) (markedPiece t P) := by
  have he : ‖pairTensor (-P)‖ ≤ C := by
    have hs : pairTensor (-P) = -pairTensor P := by ext i; rfl
    rwa [hs,norm_neg]
  apply ((pure_component (Fiber t true) K).box
    (Component.constant K (Wick.gaussian (Fiber t false) (pairTensor (-P))))
    (glue (marked t) K)).weaken
  rw [one_mul]
  apply (gaussian_norm _ he).trans
  have hc := (norm_nonneg _).trans h
  exact single_le_sum (f := fun s : A → Bool => gaussianSize (Fiber s false) C)
    (fun s _ => by unfold gaussianSize; positivity) (mem_univ t)

theorem wick_expansion (A : Type) [Fintype A] [DecidableEq A] {P : Matrix K K ℝ} {C : ℝ}
    (h : ‖pairTensor P‖ ≤ C) :
    Expansion (degrees (A := A)) (cost A C) (wickVector A P) :=
  ⟨fun t => markedPiece t P,marked_component h,marked_sum A P⟩

end Chaos

end Subthree.Frob.Residual.Retain
