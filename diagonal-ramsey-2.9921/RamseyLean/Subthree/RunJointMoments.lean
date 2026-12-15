import Subthree.RetentionPriorSeparation

/-! Common Gaussian moment prediction for the actual remainder and any one regular array of quadratic generators. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}

open Cells Wick
variable {E F Z : Projector R.Row}
variable {I : ℕ → Type} [∀ i, Fintype (I i)] {y : ∀ i, R.Row i → Vec (I i)}

theorem ThreePieces.joint_moments (h : R.ThreePieces E F Z) (j : Bool)
    (hy : Quad.Family R.rowWeights R.pwr y) (P₀ : Level R.Row) :
    ∃ L : ℕ → Level R.Row, (∀ l, (L l).Finer P₀) ∧
      (∀ {k l}, k ≤ l → (L l).Finer (L k)) ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
      Level.Accurate R.rowWeights (rowPower A (joined y (R.pieceVectors Z j))) L
        (reference A (joined_moments hy.moments (h.regime j).moments)
          (separated_family hy (h.regime j))) :=
  independent_partitions hy.moments (h.regime j).moments (hy.diffuse R.pwr_limit)
    (h.regime j).diffuse hy.growth (h.gram_growth j) (separated_family hy (h.regime j)) P₀

end Subthree.Run
