import Subthree.RunColumnPair

/-! The coefficient pair bound holds at every fixed order, uniformly over all descendants of a fixed coarse level. -/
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

theorem column_pair_moments (j : Bool) (Z : Projector R.Row)
    (hy : Quad.Family R.rowWeights R.pwr y) (δ : ℝ) (D : Level R.Row) (p : ℕ) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ᶠ i in U, ∀ H : Level R.Row, ∀ h : H.Finer D,
      ∀ B : R.CellCharts Z j y δ H i, BlockPair h B p b := by
  obtain ⟨c,hc,hl⟩ := rawPair_level j (R.piece_moments j Z) D p
  obtain ⟨d,hd,hq⟩ := rawPair_level j (tensorRows_moments hy.moments hy.moments) D p
  let u := ((1/√δ)^2)^(4*p)*c
  let v := ((1/√δ*(1/√δ))^2)^(4*p)*d
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hb : 1 ≤ 1+u+v := by linarith
  refine ⟨1+u+v,hb,?_⟩
  filter_upwards [hl,hq] with i hi hg H h B
  exact block_bound h B hi hg (show u ≤ _ by linarith) (show v ≤ _ by linarith) hb

theorem MixedHierarchy.pairs (k p : ℕ) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ᶠ i in U, ∀ l, ∀ hkl : k ≤ l, ∀ B : G.Charts l i,
      BlockPair (G.nested hkl) B p b := by
  obtain ⟨b,hb,hu⟩ := column_pair_moments j Z G.regular G.δ (G.levels k) p
  exact ⟨b,hb,hu.mono fun _ hi _ hkl => hi _ (G.nested hkl)⟩

end Subthree.Run
