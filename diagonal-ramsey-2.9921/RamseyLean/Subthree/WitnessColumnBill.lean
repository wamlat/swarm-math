import Subthree.WitnessSurcharge

/-! Passing from retained to original mass loses only a bounded amount in the mean upper estimate. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def columnBill (i : ℕ) (l : Bool) (x : Outcome R i) :=
  d.stayed i x * d.columnCharge i l x

def entropyBill (i : ℕ) (l : Bool) (x : Outcome R i) :=
  d.A i x * d.columnEntropy i l x

lemma stayed_zero {x : Outcome R i} (hx : ¬d.Near i x) : d.stayed i x = 0 := by
  have he (u) : ¬d.Retain i x u := fun h => hx h.1
  simp only [stayed,keep,hit_zero (he _),mul_zero,Weights.mean_const]

lemma column_bill_point {x : Outcome R i}
    (hh : d.Near i x → d.columnCharge i l x ≤ d.chargeUpper i l x) :
    d.columnBill i l x ≤ weightPrice s l * d.entropyBill i l x +
      weightPrice s l * (d.width+7) * d.A i x + 6 * (d.A i x * d.surcharge i l x) := by
  have he := d.chargeUpper_nn i l x
  apply le_trans (b := d.A i x * d.chargeUpper i l x)
  · unfold columnBill
    by_cases hx : d.Near i x
    · exact (mul_le_mul_of_nonneg_left (hh hx) (d.stayed_mem i x).1).trans
        (mul_le_mul_of_nonneg_right (d.stayed_mem i x).2 he)
    rw [d.stayed_zero hx,zero_mul]
    exact mul_nonneg (d.A_range i x).1 he
  unfold chargeUpper entropyBill
  exact le_of_eq (by ring)

lemma column_bill_active (h : Active R l) :
    ∃ C : ℝ, ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      (experiment law).mean (d.columnBill i l) ≤
        weightPrice s l * (experiment law).mean (d.entropyBill i l) + C := by
  obtain ⟨B,hb⟩ := d.surcharge_bound h
  refine ⟨weightPrice s l * (d.width+7) * 2 + 6*B,?_⟩
  filter_upwards [d.charge_upper h,hb,d.A_le] with i ht he ha law hl
  have hm := (experiment law).mean_mono (fun x => d.column_bill_point (ht x))
  rw [Weights.mean_add,Weights.mean_add,Weights.mean_scale,Weights.mean_scale,Weights.mean_scale] at hm
  have hw := d.width_pos
  have hp := weightPrice_nn s l
  have hx := mul_le_mul_of_nonneg_left (ha law hl) (show 0 ≤ weightPrice s l * (d.width+7) by positivity)
  linarith only [hm,hx,he law hl]

theorem column_bill (l : Bool) :
    ∃ C : ℝ, ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      (experiment law).mean (d.columnBill i l) ≤
        weightPrice s l * (experiment law).mean (d.entropyBill i l) + C := by
  rcases active_or_zero R l with h|⟨hp,hr⟩
  · exact d.column_bill_active h
  refine ⟨0,Eventually.of_forall fun i law _ => ?_⟩
  unfold columnBill columnCharge Pivot.logCost
  simp only [hr i,zero_mul,mul_zero,Weights.mean_const,hp,add_zero,le_refl]


end DeletionWitness

end Subthree.Run
