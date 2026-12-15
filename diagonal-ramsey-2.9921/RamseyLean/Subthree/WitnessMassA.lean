import Subthree.WitnessRowShift

/-! The first mass estimate and its version for every observable bounded after multiplication by the row mass. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def weightedRow (i : ℕ) (f : R.Row i → ℝ) (x : Outcome R i) :=
  (d.σ i).mean fun u => d.W i x u * f u

lemma row_identity (i : ℕ) (law : Weights (Path R i)) (f : R.Row i → ℝ) :
    (experiment law).mean (d.weightedRow i f) =
      law.mean fun v => (d.σ i).mean fun u => d.rowProduct i v univ u * (d.mass i u*f u) := by
  rw [experiment,joint_mean]
  apply Ent.eq_mean
  intro v _
  unfold weightedRow
  rw [(choices R i).mean_comm (d.σ i)]
  apply Ent.eq_mean
  intro u _
  rw [Weights.mean_right,d.conditional_row,goodMass,rowProduct]
  ring

theorem weighted_row_mean :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ (f : R.Row i → ℝ) (b : ℝ), 0 ≤ b →
      (∀ u, |d.mass i u*f u| ≤ b) →
      |(experiment law).mean (d.weightedRow i f) -
        (d.σ i).mean (fun u => d.mass i u*f u)| ≤ d.rowLoss (R.pwr i)*b := by
  filter_upwards [d.shift_rows] with i he law hl f b hb hf
  have hh := he law hl univ (fun _ u => d.mass i u*f u) b hb (fun _ => hf)
  rw [Weights.mean_const] at hh
  rw [d.row_identity]
  exact hh

theorem mass_A :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      |(experiment law).mean (d.A i) - d.barM i| ≤ d.rowLoss (R.pwr i) := by
  filter_upwards [d.weighted_row_mean] with i he law hl
  have hx := he law hl (fun _ => 1) 1 zero_le_one (fun u => by
    rw [mul_one,abs_of_nonneg (d.mass_range i u).1]
    exact (d.mass_range i u).2)
  unfold weightedRow at hx
  simp only [mul_one] at hx
  exact hx


end DeletionWitness

end Subthree.Run
