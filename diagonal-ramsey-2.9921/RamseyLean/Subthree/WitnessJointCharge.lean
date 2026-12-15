import Subthree.WitnessClippedLower

/-! The uniform cost of restoring the full remainder on failed triples vanishes even after exponential rescaling. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def jointCost (n : ℕ) := 2/R.c * n * Expansion.extreme (rounds n) d.blockLimit

def jointError (l : Bool) (n : ℕ) := d.jointCost n * (2*d.upperError l n)

lemma joint_tiny (l : Bool) : Tiny (d.jointError l) := by
  have ht := ((((d.upper_tiny l).const 2).extreme d.blockLimit).mul_nat).const (2/R.c)
  unfold jointError jointCost
  simp only [mul_assoc]
  exact ht

lemma blockLimit_pos : 0 < d.blockLimit :=
  mul_pos (inv_pos.mpr d.pos) (one_div_pos.mpr R.hc)

lemma jointCost_nn (n : ℕ) : 0 ≤ d.jointCost n := by
  have := d.blockLimit_pos
  have := R.hc
  unfold jointCost Expansion.extreme Expansion.coarse
  positivity

lemma extreme_tail (i : ℕ) (l : Bool) (v : Path R i) (u : R.Row i) (y : R.Col i) :
    |d.tail i l v u y| ≤ Expansion.extreme (rounds (R.pwr i)) d.blockLimit :=
  Expansion.extreme_bound (by simp [Round]) d.blockLimit_pos.le
    (fun r => d.increment_range i l r v u y) _

lemma goodMass_mem (i : ℕ) (v : Path R i) (u : R.Row i) :
    d.goodMass i v u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (hit_mem _).1 (d.mass_range i u).1,
    (mul_le_of_le_one_left (d.mass_range i u).1 (hit_mem _).2).trans (d.mass_range i u).2⟩


end DeletionWitness

end Subthree.Run
