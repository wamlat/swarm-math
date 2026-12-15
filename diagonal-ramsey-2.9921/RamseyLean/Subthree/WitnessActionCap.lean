import Subthree.GrowthLinear

/-! On the event of controlled column mass, a row action above the linear threshold is exponentially rare under the selected row law. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def rowCoefficient := |log d.ξ⁻¹| + ((d.exponent+2:ℕ):ℝ)

lemma rounds_ge (n : ℕ) : 1 ≤ (rounds n:ℝ) :=
  (ell_one n).trans (ell_rounds n)

lemma rowCoefficient_bound (n : ℕ) : d.rowCost n ≤ d.rowCoefficient * rounds n := by
  rw [rowCost,rowCoefficient,add_mul]
  exact add_le_add ((le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _) (rounds_ge n)))
    (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left zero_le_one).trans (ell_rounds n)) (Nat.cast_nonneg _))

def capAction (l : Bool) :=
  Growth.cutoff (s.price l) R.δ R.c d.rowCoefficient d.width (2*d.width+2)

lemma capAction_nn (l : Bool) : 0 ≤ d.capAction l := by
  obtain ⟨_,hi⟩ := (R.matrix_input l).exists
  have hp := d.width_pos
  exact Growth.cutoff_nn hi.tests (by unfold rowCoefficient; positivity) hp.le (by positivity)

def excessEvent (i : ℕ) (l : Bool) (x : Outcome R i) (u : R.Row i) :=
  d.capAction l * rounds (R.pwr i) < d.rowAction i l x u

lemma excess_mass (l : Bool) :
    ∀ᶠ i in U, ∀ x, ¬d.overflow i l x →
      (d.σ i).mean (fun u => hit (d.excessEvent i l x u)) ≤ rowTail d.width (R.pwr i) := by
  filter_upwards [d.ready,R.matrix_input l,d.rise_bounds l] with i hi hL hr x hx
  have hz : d.Z i l x ≤ 2 := (le_of_not_gt hx).trans (by linarith only [hr.2])
  exact Growth.high_rows hL.tests hi.restricted.1 (d.rowCoefficient_bound (R.pwr i))
    (rounds_ge _) d.width_pos.le (d.column_range i l x) hz _


end DeletionWitness

end Subthree.Run
