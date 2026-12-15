import Subthree.ChaosGaussianShift

/-! Wick tensors with arbitrary finite slot types and a specified reference covariance. -/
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
open MeasureTheory Regular

def wickVector (A : Type) [Fintype A] [DecidableEq A] (P : Matrix K K ℝ) (x : Vec K) :=
  Tensor.vec (fun t : A → K => shifted (fun a => x (t a) ()) (fun a b => -P (t a) (t b)))

def across (P : Matrix K K ℝ) (t : A → K) (u : B → K) : A ⊕ B → A ⊕ B → ℝ
  | .inl _, .inl _ => 0
  | .inr _, .inr _ => 0
  | .inl i, .inr j => P (t i) (u j)
  | .inr j, .inl i => P (u j) (t i)

omit [Fintype A] [Fintype B] [Fintype K] [DecidableEq K] [DecidableEq A] [DecidableEq B] in
lemma across_cancel (P : Matrix K K ℝ) (t : A → K) (u : B → K) :
    (fun a b => P (Sum.elim t u a) (Sum.elim t u b) +
      disjoint (fun i j => -P (t i) (t j)) (fun i j => -P (u i) (u j)) a b) = across P t u := by
  funext a b
  cases a <;> cases b <;> simp [across,disjoint]


end Chaos

end Subthree.Frob.Residual.Retain
