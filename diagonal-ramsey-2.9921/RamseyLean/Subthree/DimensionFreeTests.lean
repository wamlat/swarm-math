import Subthree.SquareThreshold

/-! Uniform quadratic orthogonality extends to all finite-dimensional regular observations of a graph remainder. -/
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


open Residual.Localize

lemma limited_test (j : Bool) (k : ℕ) {A B ε : ℝ} (ha : 1 ≤ A) (hb : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ i in U, LimitedTest (R.rowWeights i) (R.pieceVectors Z j i) k (R.pwr i) A B ε := by
  filter_upwards [(h.remainder j).2 k ha hb he] with i hi I _ y hy hf
  have hh := (le_abs_self _).trans (hi y hy hf)
  rw [triple,R.piece_gram]
  simpa only [squareTest,Tensor.kernel,pow_two,mul_comm (R.kernel (R.part Z j) i _ _)] using hh

theorem square_test (j : Bool) {A B ε : ℝ} (ha : 1 ≤ A) (hb : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ i in U, SquareTest (R.rowWeights i) (R.pieceVectors Z j i) (R.pwr i) A B ε := by
  let D := |Weighted.momentBound (tailRate (s.price j) R.δ R.c)
    (2*Weighted.rowBudget (s.price j) R.δ) 4|
  obtain ⟨δ,k,hd,hk,hu⟩ := square_threshold (show 0 ≤ D from abs_nonneg _) hb he A
  filter_upwards [R.piece_prior j,h.limited_test j k ha hb (half_pos he)] with i hp hi
  have h₄ : Tensor.gramMoment (R.rowWeights i) (R.pieceVectors Z j i) 4 ≤ D :=
    (higher_prior (hp Z).1 4).trans (le_abs_self _)
  intro K _ v hv
  exact remove_dimension (l := R.pwr i) h₄ hd hk hu hi v hv


end ThreePieces

end Subthree.Run
