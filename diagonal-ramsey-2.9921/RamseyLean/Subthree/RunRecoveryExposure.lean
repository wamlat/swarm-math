import Subthree.RunRecoveryRestricted

/-! All three count pairings vanish together on a positive cell before refinement. -/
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

theorem ThreePieces.exposure_zero (h : R.ThreePieces E F Z) (j : Bool)
    (hy : Quad.Family R.rowWeights R.pwr y) (hp : 0 < prob R.rowWeights T) (b δ : ℝ) :
    Tendsto (fun i => exposure (condition R.rowWeights T i) (R.pieceVectors E j i) (y i)
      (R.pieceVectors Z j i) b δ) U (𝓝 0) := by
  have ho := conditional_offset hp R.pwr_limit ((R.piece_prior j).mono fun _ hi =>
    ⟨div_pos (hi E).1.cost (hi E).1.power,(hi E).1.variance⟩)
  have hl := h.linear_pairing j hp
  have hq := h.1.conditional_square j hy hp
  have ht := (ho.const_mul (1+b/δ)).add ((hl.const_mul (1/δ)).add (hq.const_mul ((1/δ)^2)))
  simp only [mul_zero,add_zero] at ht
  exact ht

end Subthree.Run
