import Subthree.DominatedPrior

/-! Realize every projected overlap on the original row space and obtain all prior bounds uniformly in the projector. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

open Residual
variable (E : Projector R.Row) (j : Bool)

def pieceVectors (i : ℕ) : R.Row i → Tensor.Vec (R.Row i) :=
  Classical.choose (realize (R.kernel_pos (R.part_positive E j) i))

theorem piece_gram (i : ℕ) :
    Tensor.kernel (R.pieceVectors E j i) = R.kernel (R.part E j) i :=
  Classical.choose_spec (realize (R.kernel_pos (R.part_positive E j) i))

theorem piece_order (i : ℕ) :
    (_root_.Matrix.of ((R.x i).X j) -
      _root_.Matrix.of (Tensor.kernel (R.pieceVectors E j i))).PosSemidef := by
  rw [piece_gram]
  have h : _root_.Matrix.of ((R.x i).X j) - _root_.Matrix.of (R.kernel (R.part E j) i) =
      _root_.Matrix.of (R.kernel (R.part E.complement j) i) := by
    ext w v
    simp only [_root_.Matrix.sub_apply,_root_.Matrix.of_apply]
    exact sub_eq_of_eq_add' (R.kernel_sum E j i w v).symm
  rw [h]
  exact R.kernel_pos (R.part_positive E.complement j) i

theorem piece_prior :
    ∀ᶠ i in U, ∀ D : Projector R.Row,
      Prior (R.rowWeights i) (R.pieceVectors D j i) (R.pwr i)
        ((2/R.c)^2) (Weighted.cost (s.price j) R.δ R.c)
        (tailRate (s.price j) R.δ R.c) (2*Weighted.rowBudget (s.price j) R.δ) ∧
      Projected (R.rowWeights i) (R.pieceVectors D j i) (R.pwr i)
        (projRate (s.price j) R.δ R.c) := by
  filter_upwards [R.matrix_input j] with i hi
  exact fun D => dominated_prior hi (R.piece_order D j i)

end Subthree.Run
