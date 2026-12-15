import Subthree.WitnessTailScale

/-! An explicit column allowance. Only the final term retains the negative part of the mean bias. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def cubic (n : ℕ) := exp 1 * (rounds n:ℝ) ^ 3 * d.radius n ^ 3

def linearCost (n : ℕ) := rounds n * (exp 1+1) * d.radius n

def coarseCost (n : ℕ) := Expansion.coarse (rounds n) 1 (exp 1)

def minusB (i : ℕ) (l : Bool) (y : R.Col i) := max (-d.base i l y) 0

def tailBound (i : ℕ) (l : Bool) (v : Path R i) (y : R.Col i) :=
  d.cubic (R.pwr i) + d.linearCost (R.pwr i) * hit (¬ d.central i l y) +
    coarseCost (R.pwr i) * hit (¬ d.GoodColumn i l v y) +
    rounds (R.pwr i) * d.minusB i l y

def ceiling (n : ℕ) := d.cubic n + d.linearCost n + coarseCost n + rounds n

lemma cubic_nn (n : ℕ) : 0 ≤ d.cubic n := by
  have := d.radius_nn n
  unfold cubic
  positivity

lemma linearCost_nn (n : ℕ) : 0 ≤ d.linearCost n := by
  have := d.radius_nn n
  unfold linearCost
  positivity

lemma coarseCost_nn (n : ℕ) : 0 ≤ coarseCost n := by
  unfold coarseCost Expansion.coarse
  positivity

lemma minusB_mem (i : ℕ) (l : Bool) (y : R.Col i) : d.minusB i l y ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨le_max_right _ _,max_le ?_ zero_le_one⟩
  suffices -1 ≤ d.base i l y by linarith only [this]
  unfold base Features.expect
  rw [← (d.ρ i).mean_const (-1)]
  apply (d.ρ i).mean_mono
  intro v
  have h := (d.H_range i l v y).1
  unfold H columnFactor at h
  linarith only [h]

lemma ceiling_nn (n : ℕ) : 0 ≤ d.ceiling n :=
  add_nonneg (add_nonneg (add_nonneg (d.cubic_nn n) (d.linearCost_nn n))
    (coarseCost_nn n)) (Nat.cast_nonneg _)


end DeletionWitness

end Subthree.Run
