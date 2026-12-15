import Subthree.AllOrders

/-! The prior and compactness bounds on both graph remainders imply primitive vanishing and capture by pairings at every order. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}

variable {E F Z : Projector R.Row}

open Residual Residual.Flat
open scoped Classical
namespace ThreePieces
variable (h : R.ThreePieces E F Z)
include h


open Residual.Retain Tensor

omit h in
lemma rows_nonempty (R : Run P) : ∀ i, Nonempty (R.Row i) := by
  intro i
  by_contra he
  have : IsEmpty (R.Row i) := not_nonempty_iff.mp he
  have hu := (R.rowWeights i).total
  simp at hu

theorem all_orders (j : Bool) (k : ℕ) :
    NoPrimitive R.rowWeights (R.pieceVectors Z j) k := by
  have := rows_nonempty R
  exact (h.regime j).all_orders k

theorem pairings (j : Bool) (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] :
    Captured (h.regime j).moments A := by
  have := rows_nonempty R
  exact (h.regime j).pairings A

end ThreePieces

end Subthree.Run
