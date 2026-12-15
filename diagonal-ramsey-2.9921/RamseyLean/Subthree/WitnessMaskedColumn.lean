import Subthree.SamplingExpansion

/-! Record the retained column mask and the discarded mass for both colors. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


open ES

def mask (i : ℕ) (l : Bool) (y : R.Col i) : ℝ := if y ∈ d.masks i l then 1 else 0

lemma mask_mem (i : ℕ) (l : Bool) : Pattern.UnitTest (d.mask i l) := by
  intro y
  unfold mask
  split <;> simp

lemma mask_cases (i : ℕ) (l : Bool) (y : R.Col i) : d.mask i l y = 0 ∨ d.mask i l y = 1 := by
  unfold mask
  split <;> simp

def removed (i : ℕ) (l : Bool) := (R.columnWeights l i).mean fun y => 1-d.mask i l y

lemma removed_nn (i : ℕ) (l : Bool) : 0 ≤ d.removed i l :=
  (R.columnWeights l i).mean_nonneg fun y => sub_nonneg.mpr (d.mask_mem i l y).2

lemma removed_le (hi : d.Ready i) (l : Bool) : d.removed i l * R.pwr i ≤ d.M := by
  have he : d.removed i l = ES.mass (R.columnWeights l i) (d.masks i l)ᶜ := by
    rw [removed,ES.mass_mean]
    exact Ent.eq_mean _ fun y _ => by by_cases h : y ∈ d.masks i l <;> simp [mask,h]
  rw [he]
  exact hi.small l

lemma M_nn : 0 ≤ d.M := by
  obtain ⟨i,hi⟩ := d.ready.exists
  exact (mul_nonneg (d.removed_nn i true) (R.pwr_pos i).le).trans (d.removed_le hi true)


end DeletionWitness

end Subthree.Run
