import Subthree.RunCaptureRemainder

/-! For a fixed accuracy choose the array and the spectral threshold before making any choice of partition. -/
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

theorem ThreePieces.capture_regular (h : R.ThreePieces E F Z) (j : Bool) (he : 0 < ε) :
    ∃ y : ∀ i, R.Row i → Vec (R.quadIndex i), Quad.Family R.rowWeights R.pwr y ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in U,
        Captures (R.part E.complement j) R.rowWeights y (R.pieceVectors Z j) δ ε i := by
  obtain ⟨y,hy,b,hb,hq⟩ := capture_quadratic h j (half_pos he)
  have ht := pow_pos (div_pos (by norm_num : (0:ℝ) < 2) R.hc) 2
  let δ := min b ((ε/2)^2/(2/R.c)^2)
  have hd : 0 < δ := lt_min hb (div_pos (pow_pos (half_pos he) _) ht)
  have hv : (2/R.c)^2 * δ ≤ (ε/2)^2 :=
    (le_div_iff₀' ht).mp (min_le_right _ _)
  refine ⟨y,hy,δ,hd,?_⟩
  filter_upwards [hq,capture_remainder h j] with i hi hr A _ D B
  rw [regular_parts h,Matrix.add_mul,add_sub_add_comm]
  apply (norm_add_le _ _).trans_lt
  have hf := hi δ hd (min_le_left _ _) A D B
  have hg := le_of_sq_le_sq ((hr δ A D (y i) B).trans hv) (half_pos he).le
  exact (add_lt_add_of_lt_of_le hf hg).trans_eq (add_halves _)

end Subthree.Run
