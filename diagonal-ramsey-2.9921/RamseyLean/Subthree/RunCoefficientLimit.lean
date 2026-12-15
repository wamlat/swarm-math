import Subthree.RunColumnAverage

/-! The radially bounded coefficients converge to the polar image in mean square as the graph, fine level and coarse level tend to infinity in succession. -/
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

variable {D H : Level R.Row}
variable {k l : ℕ} {α : ℝ} {M : Level R.Row} (G : R.MixedHierarchy E Z j α M)

theorem MixedHierarchy.coeff_small (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ l in atTop, ∀ hkl : k ≤ l,
      ∀ᶠ i in U, ∀ B : G.Charts l i, coeffLoss (G.nested hkl) B < ε := by
  have hc := R.cellRadius_nn j
  have hd : 0 < ε/12/(1+R.cellRadius j) := by positivity
  filter_upwards [G.packed_small (show 0 < ε/12 by positivity)] with k hk
  filter_upwards [G.gram _ (pow_pos hd 2)] with l hl
  intro hkl
  filter_upwards [hk l hkl,hl,coeffLoss_bound (G.nested hkl) j Z G.regular
    G.positive (show 0 < ε/3 by positivity)] with i hi ha hb B
  have hv := (le_div_iff₀' (by positivity : 0 < 1+R.cellRadius j)).mp
    (delta_average (G.levels l) B hd (ha B))
  exact (hb B).trans_lt (by linarith only [hv,hi B])

end Subthree.Run
