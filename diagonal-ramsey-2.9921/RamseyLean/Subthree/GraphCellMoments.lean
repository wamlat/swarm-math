import Subthree.CellAverage

/-! Uniform conditional exponential moments and the resulting covariance bound, for every projected part of a graph run. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

open Cells Residual Tensor
variable (j : Bool) (F : Projector R.Row)

theorem cell_events {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (E : Event R.Row) (Z : Projector R.Row),
      ε ≤ (R.rowWeights i).mean (mark E i) →
      (condition R.rowWeights E i).avg (fun v w =>
        exp (R.cellRate j * |Tensor.kernel (R.pieceVectors Z j i) v w|)) ≤ R.cellBound j := by
  filter_upwards [R.cell_bound j (log ε⁻¹)] with i hi
  intro E Z hp
  have hh := hp.trans ((R.rowWeights i).mean_le (mark_le E i))
  apply hi
  refine ⟨Real.log_nonneg (one_le_inv₀ he |>.mpr hh),?_⟩
  intro w
  rw [Real.exp_log (by positivity),inv_mul_eq_div,le_div_iff₀ he]
  apply (mul_le_mul_of_nonneg_left hp ((condition R.rowWeights E i).nonneg _)).trans
  rw [← (condition_density R.rowWeights E i).masses]
  exact mul_le_of_le_one_right ((R.rowWeights i).nonneg _) (mark_le E i w)

theorem piece_moments : HasMoments R.rowWeights (R.pieceVectors F j) := by
  intro k
  refine ⟨Weighted.momentBound (tailRate (s.price j) R.δ R.c)
    (2*Weighted.rowBudget (s.price j) R.δ) (2*k),?_⟩
  filter_upwards [R.piece_prior j] with i hi
  rw [← power_square,abs_of_nonneg (sq_nonneg _),power_square]
  exact higher_prior (hi F).1 _

def cellRadius := √(Weighted.momentBound (R.cellRate j) (R.cellBound j) 2)

theorem cell_uniform :
    Cells.Uniform ((R.piece_moments j F).rows Bool) (R.cellRadius j) := by
  apply uniform_of_exponential (R.piece_moments j F) (R.cellRate_pos j) (R.cellBound_pos j)
  intro E hp
  obtain ⟨D,hD⟩ := positive_density hp
  filter_upwards [large (R.cell_bound j D),hD] with i hi hd
  exact hi F _ hd

end Subthree.Run
