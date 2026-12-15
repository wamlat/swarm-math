import Subthree.RunRecoveryRefine

/-! The same conditional projections that recover the regular component suppress the count component. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}


theorem ThreePieces.count_small (h : R.ThreePieces E F Z) (j : Bool)
    (hy : Quad.Family R.rowWeights R.pwr y)
    (ha : AccurateGram R.rowWeights y (R.pieceVectors Z j) R.pwr δ L) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ᶠ i in U, ∀ B : R.CellCharts Z j y δ (L l) i,
      ‖(R.part E j).rep.val i * B.proj‖ ≤ ε := by
  obtain ⟨_,hu⟩ := (R.piece_prior j).exists
  have hc := (hu E).1.cost
  filter_upwards [h.charge_small j hy ha (div_pos (pow_pos he 2) hc)] with l hl
  filter_upwards [hl,R.piece_prior j] with i hi hv B
  have ht := (hv E).1
  rw [← R.kernel_encode,← R.piece_gram]
  exact le_of_sq_le_sq ((projected_overlap B.isProj ht.power ht.cost ht.variance).trans
    ((le_div_iff₀' ht.cost).mp (hi B))) he.le

end Subthree.Run
