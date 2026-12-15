import Subthree.WitnessActive

/-! Uniform control of both active column charges on all tuples with near-unit column masses. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def escortTest (R : Run P) (i : ℕ) (l : Bool) (y : R.Col i) :=
  |Pivot.score (R.columnWeights l i) (R.pwr i) (R.exponentX l i) y|

def surcharge (i : ℕ) (l : Bool) (x : Outcome R i) :=
  Growth.scoreCost (R.columnWeights l i) (R.pwr i) (R.exponentX l i) (d.column i l x)

def chargeUpper (i : ℕ) (l : Bool) (x : Outcome R i) :=
  weightPrice s l * (d.columnEntropy i l x + d.width + 7) + 6 * d.surcharge i l x

lemma chargeUpper_nn (i : ℕ) (l : Bool) (x : Outcome R i) : 0 ≤ d.chargeUpper i l x := by
  have hn := fun y => (d.column_range i l x y).1
  have hs : 0 ≤ d.surcharge i l x := Growth.scoreCost_nn _ _ _ hn
  have ht : d.Z i l x - 1 ≤ d.columnEntropy i l x := Growth.rowCost_lower _ hn
  have hd : 0 ≤ d.columnEntropy i l x + d.width + 7 := by
    linarith only [ht,(d.Z_range i l x).1,d.width_pos]
  exact add_nonneg (mul_nonneg (weightPrice_nn s l) hd) (by positivity)

theorem charge_upper (h : Active R l) :
    ∀ᶠ i in U, ∀ x, d.Near i x → d.columnCharge i l x ≤ d.chargeUpper i l x := by
  have hs := (Slow.constant (d.width+1)).mul rounds_slow
  filter_upwards [(rounds_limit.comp R.pwr_limit).eventually (eventually_ge_atTop 2),
    exponent_small h hs,exponent_small h (hs.pow 2)] with i hk ha hb x hx
  have hr : R.exponentR l i ≤ (R.pwr i:ℝ) := by
    linarith only [h.scale i,h.rate i,weightPrice_nn s l]
  exact Growth.charge_bound (a := d.width) (K := (rounds (R.pwr i):ℝ)) (d.column_range i l x) d.width_pos.le hk (hx l)
    (h.nonneg i) ha hb (h.pos i).le hr (h.rate i)


end DeletionWitness

end Subthree.Run
