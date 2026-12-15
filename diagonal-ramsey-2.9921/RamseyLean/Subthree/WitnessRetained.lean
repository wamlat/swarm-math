import Subthree.WitnessActionAverage

/-! A common test for the two column masses and a row cutoff chosen on the smaller power scale. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def Near (i : ℕ) (x : Outcome R i) :=
  ∀ l, rounds (R.pwr i) * |d.Z i l x-1| ≤ 1

def Retain (i : ℕ) (x : Outcome R i) (u : R.Row i) :=
  d.Near i x ∧ eps (R.pwr i) * d.absAction i x u ≤ 1

def keep (i : ℕ) (x : Outcome R i) (u : R.Row i) := hit (d.Retain i x u)

def dropWeight (i : ℕ) (x : Outcome R i) (u : R.Row i) := 1 - d.keep i x u

lemma drop_mem (i : ℕ) (x : Outcome R i) (u : R.Row i) :
    d.dropWeight i x u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (hit_mem _).2, sub_le_self _ (hit_mem _).1⟩

lemma drop_point (i : ℕ) (x : Outcome R i) (u : R.Row i) :
    d.dropWeight i x u ≤ rounds (R.pwr i) * (|d.Z i true x-1| + |d.Z i false x-1|) +
      eps (R.pwr i) * d.absAction i x u := by
  have hn := eps_pos (Nat.cast_pos.mp (R.pwr_pos i))
  have ha := d.absAction_nn i x u
  by_cases h : d.Retain i x u
  · rw [dropWeight,keep,hit_one h,sub_self]
    positivity
  apply (d.drop_mem i x u).2.trans
  by_cases ht : d.Near i x
  · exact (not_le.mp (fun hu => h ⟨ht,hu⟩)).le.trans (le_add_of_nonneg_left (by positivity))
  unfold Near at ht
  push Not at ht
  obtain ⟨l,hl⟩ := ht
  apply hl.le.trans
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  cases l
  · exact le_add_of_nonneg_left (abs_nonneg _)
  · exact le_add_of_nonneg_right (abs_nonneg _)


end DeletionWitness

end Subthree.Run
