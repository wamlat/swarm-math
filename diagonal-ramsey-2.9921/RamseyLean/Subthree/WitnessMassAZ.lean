import Subthree.WitnessColumnAverage

/-! The second mass estimate, with a uniform explicit error for each of the two columns. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma barM_mem (i : ℕ) : d.barM i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(d.σ i).mean_nonneg fun u => (d.mass_range i u).1,
    (d.σ i).mean_le fun u => (d.mass_range i u).2⟩

def massError (l : Bool) (n : ℕ) := d.jointLoss l n + d.M/n

lemma massError_decay (l : Bool) : Rapid (d.massError l) :=
  (d.jointLoss_decay l).add (Slow.constant d.M).div_nat

lemma mask_shortfall (hi : d.Ready i) (l : Bool) :
    |d.barM i * (R.columnWeights l i).mean (d.mask i l) - d.barM i| ≤ d.M/R.pwr i := by
  rw [abs_sub_comm,← mul_one_sub,abs_mul,abs_of_nonneg (d.barM_mem i).1]
  have he : 1 - (R.columnWeights l i).mean (d.mask i l) = d.removed i l := by
    rw [removed,Weights.mean_sub,Weights.mean_const]
  rw [he,abs_of_nonneg (d.removed_nn i l)]
  exact (mul_le_of_le_one_left (d.removed_nn i l) (d.barM_mem i).2).trans
    ((le_div_iff₀ (R.pwr_pos i)).mpr (d.removed_le hi l))

theorem mass_AZ (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      |(experiment law).mean (fun x => d.A i x * d.Z i l x) - d.barM i| ≤
        d.massError l (R.pwr i) := by
  filter_upwards [d.ready,d.column_test l] with i hi he law hl
  have hx := he law hl (fun _ => 1) 1 zero_le_one (by rw [Weights.mean_const])
  unfold columnTest at hx
  simp only [mul_one] at hx
  exact (abs_sub_le _ _ _).trans (add_le_add hx (d.mask_shortfall hi l))


end DeletionWitness

end Subthree.Run
