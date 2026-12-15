import Subthree.RunCoarseChange

/-! The raw linear and square coefficients change arbitrarily little under all later refinements in the iterated limit. -/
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

open Weighted
variable {K : ℕ → Type} [∀ i, Fintype (K i)]
  {x : ∀ i, R.Row i → Vec (K i)} {D H : Level R.Row}

def Stabilizes (R : Run P) (j : Bool) {K : ℕ → Type} [∀ i, Fintype (K i)]
    (x : ∀ i, R.Row i → Vec (K i)) {L : ℕ → Level R.Row}
    (hn : ∀ {k l}, k ≤ l → (L l).Finer (L k)) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ l, ∀ hkl : k ≤ l, ∀ᶠ i in U,
    R.coarseError j x (hn hkl) i < ε

theorem signal_stable (j : Bool) {hx : HasMoments R.rowWeights x}
    (hu : Cells.Uniform (hx.rows Bool) b) (hn : ∀ {k l}, k ≤ l → (L l).Finer (L k)) :
    R.Stabilizes j x hn := by
  intro ε he
  have hv := tensorRows_uniform (hx := hx) (hy := R.graph_moments j) hu (R.graph_uniform j)
  filter_upwards [energy_stable hv hn he] with k hk
  intro l hkl
  filter_upwards [hk l hkl,coarse_le j x (hn hkl)] with i hi hc
  exact hc.trans_lt hi

theorem linear_stable (R : Run P) (Z : Projector R.Row) (j : Bool) {L : ℕ → Level R.Row}
    (hn : ∀ {k l}, k ≤ l → (L l).Finer (L k)) :
    R.Stabilizes j (R.pieceVectors Z j) hn :=
  signal_stable j (hx := R.piece_moments j Z) (R.cell_uniform j Z) hn

theorem square_stable (j : Bool) (hy : Quad.Family R.rowWeights R.pwr y)
    (hn : ∀ {k l}, k ≤ l → (L l).Finer (L k)) :
    R.Stabilizes j (tensorRows y y) hn := by
  obtain ⟨_,_,hu⟩ := all_uniform hy.moments (hy.diffuse R.pwr_limit) hy.growth Corners
  exact signal_stable j (hx := tensorRows_moments hy.moments hy.moments)
    (tensorRows_square (hy := hy.moments) hu) hn

end Subthree.Run
