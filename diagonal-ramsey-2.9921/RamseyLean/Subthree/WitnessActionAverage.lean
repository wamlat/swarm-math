import Subthree.WitnessAbsoluteAction

/-! The full mean absolute action grows at most linearly in the number of rounds. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def costCoefficient := 4*d.capBoth + 3 + |d.logPrice|

lemma costCoefficient_nn : 0 ≤ d.costCoefficient := by
  have hc := d.capBoth_nn
  unfold costCoefficient
  positivity

theorem action_absolute :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      d.weighted i law (d.absAction i) ≤ d.costCoefficient * rounds (R.pwr i) := by
  filter_upwards [d.A_le,d.signed_lower,d.overBoth_le] with i ha hs he law hl
  have ht := d.weighted_mono i law (f := fun x u => d.absAction i x u + d.totalAction i x u)
    (g := fun x u => 2 * d.capBoth * rounds (R.pwr i) + 2 * d.overBoth i x u) (d.cost_point i)
  rw [d.weighted_add,d.weighted_add,d.weighted_const,d.weighted_scale] at ht
  have hk := rounds_ge (R.pwr i)
  have hp := d.capBoth_nn
  have hw := mul_le_mul_of_nonneg_left (ha law hl)
    (by positivity : 0 ≤ 2 * d.capBoth * rounds (R.pwr i))
  have hb := mul_le_mul_of_nonneg_left ((d.benchmark_lower i).trans
    (le_add_of_nonneg_right d.pos.le)) (Nat.cast_nonneg (α := ℝ) (rounds (R.pwr i)))
  unfold costCoefficient
  linarith only [ht,hk,hw,hb,hs law hl,he law hl]

lemma totalAction_le (i : ℕ) (x : Outcome R i) (u : R.Row i) :
    d.totalAction i x u ≤ d.capBoth * rounds (R.pwr i) + d.overBoth i x u := by
  have h := le_abs_self (d.rowAction i d.j x u)
  have h' := le_abs_self (d.rowAction i (!d.j) x u)
  have hw := d.cost_point i x u
  unfold absAction totalAction at *
  linarith only [hw,h,h']


end DeletionWitness

end Subthree.Run
