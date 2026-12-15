import Subthree.RunCoarsePacked

/-! For a fixed positive cutoff, the coarse coefficient calculation is stable for every choice of fine spectral coordinates. -/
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

abbrev MixedHierarchy.Charts (l i : ℕ) := R.CellCharts Z j G.y G.δ (G.levels l) i

theorem MixedHierarchy.packed_small (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ l, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      packedError (G.nested hkl) B < ε := by
  have hd := G.positive
  have h₁ : 0 < 1/G.δ := by positivity
  have h₂ := pow_pos h₁ 2
  filter_upwards [linear_stable R Z j G.nested _ (div_pos (half_pos he) h₁),
    square_stable j G.regular G.nested _ (div_pos (half_pos he) h₂)] with k hk hk'
  intro l hkl
  filter_upwards [hk l hkl,hk' l hkl] with i hi hi' B
  exact (packed_bound (G.nested hkl) B).trans_lt
    ((add_lt_add ((lt_div_iff₀' h₁).mp hi) ((lt_div_iff₀' h₂).mp hi')).trans_eq
      (add_halves _))

end Subthree.Run
