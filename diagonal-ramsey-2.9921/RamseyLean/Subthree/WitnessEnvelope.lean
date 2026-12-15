import Subthree.WitnessAllowance

/-! The envelope dominates the required allowance in each of the three column regimes. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma tailBound_mem (i : ℕ) (l : Bool) (v : Path R i) (y : R.Col i) :
    d.tailBound i l v y ∈ Set.Icc (0:ℝ) (d.ceiling (R.pwr i)) := by
  have ha := d.cubic_nn (R.pwr i)
  have hb := d.linearCost_nn (R.pwr i)
  have hc := coarseCost_nn (R.pwr i)
  exact ⟨add_nonneg (add_nonneg (add_nonneg ha (mul_nonneg hb (hit_mem _).1))
    (mul_nonneg hc (hit_mem _).1)) (mul_nonneg (Nat.cast_nonneg _) (d.minusB_mem i l y).1),
    add_le_add (add_le_add (add_le_add le_rfl (mul_le_of_le_one_right hb (hit_mem _).2))
      (mul_le_of_le_one_right hc (hit_mem _).2))
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (d.minusB_mem i l y).2)⟩

lemma tailBound_parts (i : ℕ) (l : Bool) (v : Path R i) (y : R.Col i) :
    d.cubic (R.pwr i) ≤ d.tailBound i l v y ∧
    (¬ d.central i l y → rounds (R.pwr i) * d.minusB i l y + d.linearCost (R.pwr i) ≤
      d.tailBound i l v y) ∧
    (¬ d.GoodColumn i l v y → coarseCost (R.pwr i) ≤ d.tailBound i l v y) := by
  have ha := d.cubic_nn (R.pwr i)
  have hb := mul_nonneg (d.linearCost_nn (R.pwr i)) (hit_mem (¬ d.central i l y)).1
  have hc := mul_nonneg (coarseCost_nn (R.pwr i)) (hit_mem (¬ d.GoodColumn i l v y)).1
  have hd := mul_nonneg (Nat.cast_nonneg (rounds (R.pwr i)) (α := ℝ)) (d.minusB_mem i l y).1
  unfold tailBound
  refine ⟨by linarith only [hb,hc,hd],fun h => ?_,fun h => ?_⟩
  · rw [hit_one h,mul_one]
    linarith only [ha,hc]
  · rw [hit_one h,mul_one]
    linarith only [ha,hb,hd]


end DeletionWitness

end Subthree.Run
