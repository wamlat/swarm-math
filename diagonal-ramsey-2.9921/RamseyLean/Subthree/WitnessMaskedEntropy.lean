import Subthree.WitnessEntropyLimit

/-! The single-pivot entropy on the retained columns is uniformly close to the limiting price. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def columnCap (R : Run P) := 1+(1/R.c)^2

def singleCharge (i : ℕ) (l : Bool) (t : R.Row i) :=
  (R.columnWeights l i).mean fun y => d.mask i l y * Ent.xlog (d.H i l t y)

lemma single_bound (i : ℕ) (l : Bool) (t : R.Row i) (y : R.Col i) :
    |Ent.xlog (d.H i l t y)| ≤ columnCap R := xlog_range (d.H_range i l t y)

lemma single_formula (i : ℕ) (l : Bool) (t : R.Row i) :
    (R.columnWeights l i).mean (fun y => Ent.xlog (d.H i l t y)) =
      Subthree.J (R.blockMass l i t) (d.theta l) :=
  binary_entropy (R.columnWeights l i) (R.block l i t) (R.binary l i t) (R.mass_pos l i t) _

theorem single_uniform (l : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U, ∀ t, |d.singleCharge i l t - d.pivotJ l| ≤ ε := by
  have hx := ((Slow.constant d.M).div_nat.const (columnCap R)).zero.comp R.pwr_limit
  filter_upwards [d.ready,d.J_uniform l (half_pos he),
    hx.eventually (ge_mem_nhds (half_pos he))] with i hi hh ht t
  have hm := d.mask_error i l (d.single_bound i l t)
  rw [d.single_formula] at hm
  have hb : d.removed i l ≤ d.M/(R.pwr i:ℝ) :=
    (le_div_iff₀ (R.pwr_pos i)).mpr (d.removed_le hi l)
  have ha := hm.trans ((mul_le_mul_of_nonneg_left hb (show 0 ≤ columnCap R by unfold columnCap; positivity)).trans ht)
  exact (abs_sub_le _ _ _).trans ((add_le_add ha (hh t)).trans_eq (add_halves ε))


end DeletionWitness

end Subthree.Run
