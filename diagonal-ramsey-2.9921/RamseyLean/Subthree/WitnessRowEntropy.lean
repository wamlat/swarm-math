import Subthree.WitnessRowLogPoint

/-! Average the entropy identity and control the logarithmic correction from row normalization. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def rowEntropy (i : ℕ) (x : Outcome R i) := (d.σ i).mean fun u => Ent.xlog (d.W i x u)

def logMass (i : ℕ) (u : R.Row i) := log (d.mass i u)
def massLogMean (i : ℕ) := (d.σ i).mean fun u => Ent.xlog (d.mass i u)

lemma row_entropy_sum (hi : d.Ready i) (law : Weights (Path R i)) :
    (experiment law).mean (d.rowEntropy i) =
      (∑ r, (experiment law).mean (d.rowLog i r)) -
        ((rounds (R.pwr i):ℝ)-1) * (experiment law).mean (d.weightedRow i (d.logMass i)) := by
  rw [← Labels.mean_fin (experiment law) univ (fun x r => d.rowLog i r x),
    ← Weights.mean_scale,← Weights.mean_sub]
  apply Ent.eq_mean
  intro x _
  unfold rowEntropy rowLog weightedRow logMass
  rw [← Labels.mean_fin (d.σ i) univ (fun u r => d.W i x u * log (d.K i u (pick x r))),
    ← Weights.mean_scale,← Weights.mean_sub]
  exact Ent.eq_mean _ (d.row_log_point hi x)

lemma logMass_approx :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      |(experiment law).mean (d.weightedRow i (d.logMass i)) - d.massLogMean i| ≤
        d.rowLoss (R.pwr i) := by
  filter_upwards [d.weighted_row_mean] with i ht law hl
  have h := ht law hl (d.logMass i) 1 zero_le_one fun u => xlog_unit (d.mass_range i u)
  rw [mul_one] at h
  exact h

lemma massLogMean_le (i : ℕ) : |d.massLogMean i| ≤ 1 :=
  (Pivot.mean_abs _ _).trans ((d.σ i).mean_le fun u => xlog_unit (d.mass_range i u))


end DeletionWitness

end Subthree.Run
