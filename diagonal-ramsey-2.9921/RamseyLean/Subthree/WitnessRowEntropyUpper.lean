import Subthree.WitnessRowEntropy

/-! The unnormalized row entropy upper bound of Section 40 prior to any further restrictions. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def rowRate (i : ℕ) := (d.ρ i).mean (d.logTest i) - d.massLogMean i

def rowEntropyError (n : ℕ) :=
  rounds n * d.entropyError n + rounds n * d.rowLoss n

lemma rowEntropy_decay : Rapid d.rowEntropyError :=
  d.entropy_decay.mul_rounds.add d.rowLoss_decay.mul_rounds

lemma massLog_nonpos (i : ℕ) : d.massLogMean i ≤ 0 :=
  (d.σ i).mean_le fun u => mul_nonpos_of_nonneg_of_nonpos (d.mass_range i u).1
    (Real.log_nonpos (d.mass_range i u).1 (d.mass_range i u).2)

theorem row_entropy_upper :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      (experiment law).mean (d.rowEntropy i) ≤
        rounds (R.pwr i) * d.rowRate i + d.rowEntropyError (R.pwr i) := by
  filter_upwards [d.ready,d.logMass_approx,d.rowLog_mean] with i hi hm ht law hl
  have h := close_sum (f := fun r => (experiment law).mean (d.rowLog i r)) (ht law hl)
  have h₁ := (abs_le.mp (hm law hl)).1
  have h₂ : (1:ℝ) ≤ rounds (R.pwr i) := by exact_mod_cast rounds_pos (R.pwr i)
  have hh := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h₂)
  rw [d.row_entropy_sum hi,rowRate,rowEntropyError]
  linarith only [hh,(abs_le.mp h).2,d.massLog_nonpos i,(abs_nonneg _).trans (hm law hl)]


end DeletionWitness

end Subthree.Run
