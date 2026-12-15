import Subthree.ChaosMixedScale

/-! Restrict the Wick tensor to the block coordinates of a term of bidegree (p,q). -/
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
variable {p q : ℕ} {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {n : ℝ}

def mixedVector (p q : ℕ) (P : Matrix I I ℝ) (Q : Matrix J J ℝ) (n : ℝ)
    (x : Vec (I ⊕ J)) : Vec (Arguments I J p q) :=
  selector coordinates * wickVector (Indices p q) (scaledCov P Q n) x

lemma mixed_entry (P : Matrix I I ℝ) (Q : Matrix J J ℝ) (n : ℝ)
    (x : Vec (I ⊕ J)) (v : Arguments I J p q) :
    mixedVector p q P Q n x v () =
    wickVector (Indices p q) (scaledCov P Q n) x (coordinates v) () := by
  exact select_entry _ _ _

end Chaos

end Subthree.Frob.Residual.Retain
