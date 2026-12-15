import Subthree.PivotGraphMap

/-! Uniform operator and Frobenius bounds for graph action on the original and transposed sides. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor

open _root_.Matrix
variable (j : Bool)

def graphBound := max (2/R.c) (√(Weighted.cost (s.price j) R.δ R.c))

lemma graphBound_pos : 0 < R.graphBound j :=
  lt_of_lt_of_le (div_pos (by norm_num) R.hc) (le_max_left _ _)

theorem graph_bounds :
    ∀ᶠ i in U, Op (R.code j i ((R.x i).entries j)) (R.graphBound j) ∧
      ‖R.code j i ((R.x i).entries j)‖ ≤ R.graphBound j * R.pwr i := by
  filter_upwards [R.matrix_input j] with i hi
  refine ⟨Op.weaken (encode_op hi.op hi.budget.le) (le_max_right _ _),?_⟩
  apply encode_length _ _ (mul_nonneg (R.graphBound_pos j).le (Nat.cast_nonneg _))
  exact fun w y => (hi.size w y).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))

theorem graph_bounds_transpose :
    ∀ᶠ i in U, Op (R.code j i ((R.x i).entries j))ᵀ (R.graphBound j) ∧
      ‖(R.code j i ((R.x i).entries j))ᵀ‖ ≤ R.graphBound j * R.pwr i := by
  filter_upwards [R.graph_bounds j] with i hi
  rw [Matrix.frobenius_norm_transpose]
  exact ⟨Op.transpose hi.1 (R.graphBound_pos j).le, hi.2⟩

abbrev Scores := ∀ i, R.Row i → R.Row i → ℝ

def squareCode (i : ℕ) (S : R.Row i → R.Row i → ℝ) :=
  encode (R.rowWeights i) (R.rowWeights i) S

def overlapScore (i : ℕ) := (R.x i).X j

end Subthree.Run
