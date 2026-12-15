import Subthree.ChaosMarked

/-! Write one term of the Wick polynomial as a product of a pure tensor and a fixed Gaussian moment. -/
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

def markedPiece (t : A → Bool) (P : Matrix K K ℝ) (x : Vec K) :=
  Tensor.box (glue (marked t) K) (word fun _ : Fiber t true => x)
    (Wick.gaussian (Fiber t false) (pairTensor (-P)))

omit [DecidableEq K] [Fintype K] in
lemma marked_entry (t : A → Bool) (P : Matrix K K ℝ) (x : Vec K) (u : A → K) :
    markedPiece t P x u () =
      piece (fun i => x (u i) ()) (fun i j => -P (u i) (u j)) t := by
  simp only [markedPiece,Tensor.box,Tensor.vec,Matrix.of_apply,restrict_pair,gaussian_entry]
  rfl

omit [DecidableEq K] [Fintype K] in
lemma marked_sum (A : Type) [Fintype A] [DecidableEq A] (P : Matrix K K ℝ) (x : Vec K) :
    wickVector A P x = ∑ t : A → Bool, markedPiece t P x := by
  ext u v
  cases v
  simp only [Matrix.sum_apply,marked_entry]
  rfl

end Chaos

end Subthree.Frob.Residual.Retain
