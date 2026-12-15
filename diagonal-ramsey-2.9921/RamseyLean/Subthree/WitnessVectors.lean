import Subthree.WitnessProjection

/-! Center the normalized weights on all rows, including zero-mass rows. Both vector families have uniformly bounded length. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


def width := 1 + 1/R.c + d.ξ⁻¹

lemma width_pos : 0 < d.width := by
  have := d.pos
  have := R.hc
  unfold width
  positivity

def deviations (i : ℕ) (v u : R.Row i) := d.w i v u - Features.expect (d.ρ i) (d.w i) u

def rowVec (i : ℕ) := Bulk.columns (d.ρ i) (d.deviations i)

lemma centered_bound (i : ℕ) (v u : R.Row i) : |d.deviations i v u| ≤ d.ξ⁻¹ := by
  have ha : 0 ≤ Features.expect (d.ρ i) (d.w i) u :=
    (d.ρ i).mean_nonneg fun w => (d.w_range i w u).1
  have hb : Features.expect (d.ρ i) (d.w i) u ≤ d.ξ⁻¹ :=
    (d.ρ i).mean_le fun w => (d.w_range i w u).2
  obtain ⟨hl,hr⟩ := d.w_range i v u
  unfold deviations
  exact abs_le.mpr ⟨by linarith only [hl,hb],by linarith only [hr,ha]⟩

lemma bias_bound (i : ℕ) (l : Bool) (v : R.Row i) (y : R.Col i) :
    |R.bias d.j d.t l i v y| ≤ 1 + 1/R.c := by
  obtain ⟨hl,hr⟩ := d.H_range i l v y
  unfold H columnFactor at hl hr
  exact abs_le.mpr ⟨by linarith only [hl,hl.trans hr],by linarith only [hr]⟩

lemma column_bound {V W : Type} [Fintype V] (ρ : Weights V) {Q : V → W → ℝ}
    {C : ℝ} (hc : 0 ≤ C) (hq : ∀ v y, |Q v y| ≤ C) (y : W) :
    ‖Bulk.columns ρ Q y‖ ≤ C := by
  apply le_of_sq_le_sq _ hc
  rw [Bulk.columns,Pivot.scalar_sq,Weighted.energy]
  exact ρ.mean_le fun v => sq_le_sq.mpr ((hq v y).trans (le_abs_self C))

lemma rowVec_bound (i : ℕ) (u : R.Row i) : ‖d.rowVec i u‖ ≤ d.width :=
  (column_bound _ (inv_pos.mpr d.pos).le (d.centered_bound i) u).trans
    (le_add_of_nonneg_left (by have := R.hc; positivity))

lemma biasVec_bound (i : ℕ) (l : Bool) (y : R.Col i) : ‖d.biasVec i l y‖ ≤ d.width :=
  (column_bound _ (by have := R.hc; positivity) (d.bias_bound i l) y).trans
    (le_add_of_nonneg_right (inv_pos.mpr d.pos).le)


end DeletionWitness

end Subthree.Run
