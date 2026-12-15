import Subthree.RunRecoveryExposure

/-! At positive limiting cell masses a single norm bound works independently of the cell and the partition. -/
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

theorem conditional_radius (j : Bool) (E : Projector R.Row)
    (hp : 0 < prob R.rowWeights T) :
    ∀ᶠ i in U, ‖encode (condition R.rowWeights T i) (condition R.rowWeights T i)
      (Tensor.kernel (R.pieceVectors E j i))‖ ≤ R.cellRadius j := by
  obtain ⟨D,hD⟩ := positive_density hp
  filter_upwards [large (R.cell_bound j D),hD] with i hi hd
  have ht := absolute_moments (R.cellRate_pos j) (hi E _ hd) 2
  apply Real.le_sqrt_of_sq_le
  rw [← real_inner_self_eq_norm_sq,encode_inner,← Weights.avg_rows]
  simp only [sq_abs] at ht
  simpa only [pow_two] using ht

end Subthree.Run
