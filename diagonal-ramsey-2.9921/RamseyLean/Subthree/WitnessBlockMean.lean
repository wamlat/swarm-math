import Subthree.WitnessBlockTests

/-! The expectation of a single increment is the gain of Section 36 on every positive-mass row. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma increment_mean (hi : d.Ready i) (l : Bool) (u : R.Row i)
    (hu : 0 < (d.σ i).mass u) (y : R.Col i) :
    (d.ρ i).mean (Sampling.factors (d.increment i l) u y) = d.gain i l u y := by
  unfold Sampling.factors increment Sampling.term H columnFactor gain Bulk.part
  simp only [mul_add,mul_one,Weights.mean_sub,Weights.mean_add,Weights.mean_const]
  have hw := d.w_mean hi u hu
  rw [Features.expect] at hw
  rw [hw,add_sub_cancel_left]

lemma expected (hi : d.Ready i) (l : Bool) (A : R.Row i → R.Col i → ℝ) (F : ℝ → ℝ) :
    Sampling.value (d.σ i) (R.columnWeights l i) A
        (fun u y => F ((d.ρ i).mean (Sampling.factors (d.increment i l) u y))) =
    Sampling.value (d.σ i) (R.columnWeights l i) A (fun u y => F (d.gain i l u y)) := by
  apply Ent.eq_mean
  intro u hu
  exact Ent.eq_mean _ fun y _ => by simp only [d.increment_mean hi l u hu y]

abbrev Slot (R : Run P) (i : ℕ) := Fin (blockSize (R.pwr i))

abbrev Round (R : Run P) (i : ℕ) := Fin (rounds (R.pwr i))

def slots (R : Run P) (i : ℕ) : Weights (Slot R i) :=
  Sampling.uniform (blockSize_pos (Nat.cast_pos.mp (R.pwr_pos i)))

def blockInc (i : ℕ) (l : Bool) (r : Round R i) (v : Path R i) :=
  blockTerm (slots R i) (d.increment i l) r v


end DeletionWitness

end Subthree.Run
