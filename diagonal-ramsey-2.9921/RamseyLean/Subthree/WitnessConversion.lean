import Subthree.WitnessDifference

/-! Use the weighted operator bound with the pivot fixed, then average. This controls the conversion despite the dependence of K on both rows. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def tilted (i : ℕ) (l : Bool) (u v : R.Row i) :=
  d.theta l * R.maskedX i (d.masks i) l u v

def expectedGain (i : ℕ) (l : Bool) :=
  (d.σ i).mean fun u => (d.ρ i).mean fun v => (d.K i u v - 1) * d.tilted i l u v

def conversion (l : Bool) (n : ℕ) := d.price l n * deviationCost R.c n

lemma conversion_decay (l : Bool) : Rapid (d.conversion l) :=
  ((deviation_degree R.c).left (d.price_slow l)).rapid (by norm_num)

lemma profit_approx (hi : d.Ready i) (l : Bool) :
    |d.profit i l - d.expectedGain i l| ≤ d.conversion l (R.pwr i) := by
  unfold profit expectedGain tilted
  rw [← Weights.mean_sub]
  simp only [← Weights.mean_sub,← mul_sub,d.difference_eq]
  rw [(d.σ i).mean_comm (d.ρ i)]
  apply (Pivot.mean_abs _ _).trans
  apply (d.ρ i).mean_le
  intro v
  have hf (u) : |d.K i u v - 1| ≤ 1 := by
    obtain ⟨ha,hb⟩ := d.K_range i u v
    exact abs_le.mpr ⟨by linarith only [ha],by linarith only [hb]⟩
  have he := Bulk.separated (d.control hi l).2 zero_le_one (deviation_nn R i)
    (f := fun u => d.K i u v - 1) hf (d.diff_le i l v)
  rw [one_mul] at he
  exact he


end DeletionWitness

end Subthree.Run
