import Subthree.RunCountProjection

/-! One hierarchy carries the packed array, standardized deviations at every order and the approximation of the non-count score. -/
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


structure MixedHierarchy (E Z : Projector R.Row) (j : Bool) (ε : ℝ) (M : Level R.Row) where
  y : ∀ i, R.Row i → Vec (R.quadIndex i)
  regular : Quad.Family R.rowWeights R.pwr y
  δ : ℝ
  positive : 0 < δ
  levels : ℕ → Level R.Row
  finer : ∀ l, (levels l).Finer M
  nested : ∀ {k l}, k ≤ l → (levels l).Finer (levels k)
  moments : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
    Standard A R.rowWeights y (R.pieceVectors Z j) R.pwr δ levels
  gram : AccurateGram R.rowWeights y (R.pieceVectors Z j) R.pwr δ levels
  recovery : ∀ᶠ l in atTop, ∀ᶠ i in U, ∀ B : R.CellCharts Z j y δ (levels l) i,
    R.capture E j i B.proj ≤ ε

theorem ThreePieces.mixed_hierarchy (h : R.ThreePieces E F Z) (j : Bool) (he : 0 < ε)
    (M : Level R.Row) : Nonempty (R.MixedHierarchy E Z j ε M) := by
  obtain ⟨y,hy,δ,hd,hc⟩ := h.capture_regular j (half_pos he)
  obtain ⟨L,hf,hn,hg⟩ := h.standardized_partitions j hy M
  have ha := accurateGram hd hy (n := R.pwr) (z := R.pieceVectors Z j) (L := L)
    (fun A _ _ _ => hg A δ hd)
  refine ⟨⟨y,hy,δ,hd,L,hf,hn,fun A _ _ _ => hg A δ hd,ha,?_⟩⟩
  filter_upwards [h.count_small j hy ha (half_pos he)] with l hl
  filter_upwards [hl,hc] with i hi hr B
  apply (projection_error_le R E j i B.proj).trans
  exact (add_le_add (hi B) (hr _ _ B).le).trans_eq (add_halves _)

end Subthree.Run
