import Subthree.RunRecoveryRadius

/-! Estimate the count pairing for each cell with a separate allowance on null labels. -/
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

abbrev CellCharts (R : Run P) (E : Projector R.Row) (j : Bool)
    (y : ∀ i, R.Row i → Vec (R.quadIndex i)) (δ : ℝ) (M : Level R.Row) (i : ℕ) :=
  Coordinates (finiteSplit R.rowWeights M i) (y i) (R.pieceVectors E j i) (R.pwr i) δ

lemma cellRadius_nn (R : Run P) (j : Bool) : 0 ≤ R.cellRadius j := Real.sqrt_nonneg _

theorem ThreePieces.cell_charge (h : R.ThreePieces E F Z) (j : Bool)
    (hy : Quad.Family R.rowWeights R.pwr y) (δ : ℝ) (M : Level R.Row) (he : 0 < ε) :
    ∀ᶠ i in U, ∀ a : M.Label, ∀ B : R.CellCharts Z j y δ M i,
      B.charge (R.pieceVectors E j i) a ≤
      ε + R.cellRadius j * B.delta a + (2/R.c)^2 * rare R.rowWeights M a := by
  obtain ⟨k,b,hb⟩ := hy
  rw [eventually_all]
  intro a
  by_cases hp : 0 < prob R.rowWeights (M.event a)
  · have ht := h.exposure_zero j (y := y) ⟨k,b,hb⟩ hp b δ
    filter_upwards [conditional_radius j E hp,hb,ht.eventually (gt_mem_nhds he)]
      with i hi hc hu B
    rw [rare,Sampling.hit_zero (not_not.mpr hp),mul_zero,add_zero]
    exact (B.charge_bound _ a hc.length hi).trans (add_le_add_left hu.le _)
  filter_upwards [R.piece_prior j] with i hi B
  rw [rare,Sampling.hit_one hp,mul_one]
  exact (B.charge_le _ a (hi E).1.size).trans (le_add_of_nonneg_left
    (add_nonneg he.le (mul_nonneg (R.cellRadius_nn j) (B.delta_nonneg a))))

end Subthree.Run
