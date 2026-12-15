import Subthree.WitnessChargeUpper

/-! The tested absolute escort score costs a bounded amount in the full two-stage experiment. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma escort_bound (h : Active R l) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ i in U,
      (R.columnWeights l i).mean (fun y => (escortTest R i l y)^2) ≤ b^2 := by
  obtain ⟨C,hc⟩ := h.bound
  refine ⟨|C|+1, by positivity, ?_⟩
  filter_upwards [hc] with i hi
  simp only [escortTest,sq_abs]
  apply ((le_abs_self _).trans hi).trans
  linarith only [sq_nonneg |C|,le_abs_self C,abs_nonneg C]

lemma masked_test {b : ℝ} {z : R.Col i → ℝ} (hz : ∀ y, 0 ≤ z y)
    (ht : (R.columnWeights l i).mean (fun y => (z y)^2) ≤ b^2) :
    d.barM i * (R.columnWeights l i).mean (fun y => d.mask i l y * z y) ≤ 1+b^2 := by
  apply (mul_le_of_le_one_left ((R.columnWeights l i).mean_nonneg fun y =>
    mul_nonneg (d.mask_mem i l y).1 (hz y)) (d.barM_mem i).2).trans
  have he := (R.columnWeights l i).mean_mono (f := fun y => d.mask i l y * z y)
    (g := fun y => 1+(z y)^2) fun y =>
      (mul_le_of_le_one_left (hz y) (d.mask_mem i l y).2).trans
        (by linarith only [sq_nonneg (z y-1),sq_nonneg (z y)])
  rw [Weights.mean_add,Weights.mean_const] at he
  linarith only [he,ht]

theorem surcharge_bound (h : Active R l) :
    ∃ C : ℝ, ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      (experiment law).mean (fun x => d.A i x * d.surcharge i l x) ≤ C := by
  obtain ⟨b,hb,ht⟩ := escort_bound h
  refine ⟨1+b^2+b, ?_⟩
  filter_upwards [ht,d.column_test l,
    ((d.jointLoss_decay l).zero.comp R.pwr_limit).eventually (ge_mem_nhds zero_lt_one)]
    with i hz he ha law hl
  change d.jointLoss l (R.pwr i) ≤ 1 at ha
  have hx := (abs_le.mp (he law hl _ b hb hz)).2
  have hd := d.masked_test (l := l) (z := escortTest R i l) (fun _ => abs_nonneg _) hz
  change (experiment law).mean (d.columnTest i l (escortTest R i l)) ≤ _
  linarith only [hx,hd,mul_le_mul_of_nonneg_right ha hb]


end DeletionWitness

end Subthree.Run
