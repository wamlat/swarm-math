import Subthree.WitnessMeanBudget

/-! Combining the two colors leaves the deleted price and at most half of the strict gap. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


theorem column_price (l : Bool) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      (experiment law).mean (d.columnBill i l) ≤ rounds (R.pwr i) *
        (d.barM i * (weightPrice s l * d.pivotJ l) + ε) + C := by
  obtain ⟨C,hc⟩ := d.column_bill l
  have hw := weightPrice_nn s l
  have hp : 0 < weightPrice s l + 1 := by positivity
  have hε := div_pos he hp
  refine ⟨C,?_⟩
  filter_upwards [hc,d.column_entropy l hε] with i ha hb law hl
  have ht := (abs_le.mp (hb law hl)).2
  change (experiment law).mean (d.entropyBill i l) - _ ≤ _ at ht
  have hx : weightPrice s l * (ε/(weightPrice s l + 1)) ≤ ε := by
    linarith only [hε,div_mul_cancel₀ ε hp.ne']
  linarith only [ha law hl,mul_le_mul_of_nonneg_left ht hw,
    mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) (rounds (R.pwr i)))]

theorem two_prices :
    ∃ C : ℝ, ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      (experiment law).mean (d.columnBill i true) + (experiment law).mean (d.columnBill i false) -
        d.barM i * (rounds (R.pwr i) * histRate P d.j) ≤
        rounds (R.pwr i) * (d.barM i * d.logPrice + d.ξ/2) + C := by
  have he : 0 < d.ξ/4 := by have hp := d.pos; positivity
  obtain ⟨B,hb⟩ := d.column_price true he
  obtain ⟨C,hc⟩ := d.column_price false he
  refine ⟨B+C,?_⟩
  filter_upwards [hb,hc] with i ha hd law hl
  rw [d.price_identity,billRate]
  linarith only [ha law hl,hd law hl]


end DeletionWitness

end Subthree.Run
