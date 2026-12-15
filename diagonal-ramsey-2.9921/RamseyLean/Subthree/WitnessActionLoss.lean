import Subthree.GrowthWeightedTail

/-! Explicit uniform loss for the two classes of exceptional events after multiplication by the row weight. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def actionBound (n : ℕ) := 2/R.c * n * d.envelope n

def actionLoss (n : ℕ) :=
  d.envelope n * d.actionBound n * (growthRisk n + rowTail d.width n)

lemma actionLoss_decay : Rapid d.actionLoss := by
  have hx := ((d.tiny_sq growth_tiny).mul_nat.rapid.add (row_tail_decay d.width)).const (2/R.c)
  apply hx.congr
  exact Eventually.of_forall fun n => by
    unfold actionLoss actionBound envelope
    ring

lemma action_size (l : Bool) :
    ∀ᶠ i in U, ∀ x u, |d.rowAction i l x u| ≤ d.actionBound (R.pwr i) := by
  filter_upwards [R.matrix_input l] with i h x u
  have hc := R.hc
  unfold rowAction Ent.action
  apply (Pivot.mean_abs _ _).trans
  apply (R.columnWeights l i).mean_le
  intro y
  have hy := d.column_range i l x y
  rw [abs_mul,abs_of_nonneg hy.1]
  exact mul_le_mul (h.size u y) hy.2 hy.1 (by positivity)

lemma high_risk (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      risk (experiment law) (d.σ i) (d.excessEvent i l) ≤
        growthRisk (R.pwr i) + rowTail d.width (R.pwr i) := by
  filter_upwards [d.excess_mass l,d.Z_tail l] with i hh ht law hl
  exact Growth.two_stage (ht law hl) (by unfold rowTail; positivity) hh


end DeletionWitness

end Subthree.Run
