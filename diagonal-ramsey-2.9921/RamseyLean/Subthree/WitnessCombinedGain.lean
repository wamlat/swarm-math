import Subthree.WitnessConversion

/-! Combine the two colors before applying the pivot inequality. This retains the signed score even on nonedges. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def score (i : ℕ) := R.maskedScore d.j d.t i (d.masks i)

def scoreMean (i : ℕ) := (d.σ i).mean fun u => (d.ρ i).mean (d.score i u)

def gainTotal (i : ℕ) := d.expectedGain i d.j + d.expectedGain i (!d.j)

lemma tilted_sum (i : ℕ) (u v : R.Row i) :
    d.tilted i d.j u v + d.tilted i (!d.j) u v = d.score i u v := by
  cases hj : d.j <;> simp [tilted,theta,mixing,score,maskedScore,hj]

lemma gain_total (i : ℕ) :
    d.gainTotal i = (d.σ i).mean fun u => (d.ρ i).mean fun v =>
      (d.K i u v - 1) * d.score i u v := by
  unfold gainTotal expectedGain
  rw [← Weights.mean_add]
  exact Ent.eq_mean _ fun u _ => by
    rw [← Weights.mean_add]
    exact Ent.eq_mean _ fun v _ => by rw [← mul_add,d.tilted_sum]

lemma score_mean_le (hi : d.Ready i) :
    d.scoreMean i ≤ d.barM i - R.deletedPrice d.j d.t/d.F - 2*d.ξ := by
  have ht := excess_iff.mp hi.rows.2.2
  rw [Weights.mean_sub] at ht
  change R.deletedPrice d.j d.t/d.F + 2*d.ξ ≤ d.barM i - d.scoreMean i at ht
  linarith only [ht]


end DeletionWitness

end Subthree.Run
