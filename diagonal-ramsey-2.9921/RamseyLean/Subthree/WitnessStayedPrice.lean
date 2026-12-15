import Subthree.WitnessHistoryPrice

/-! Replacing the retained mass in the graph history price costs at most one in expectation. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma dropped (i : ℕ) (law : Weights (Path R i)) :
    d.weighted i law (d.dropWeight i) =
      (experiment law).mean (d.A i) - (experiment law).mean (d.stayed i) := by
  unfold dropWeight
  rw [d.weighted_sub,d.weighted_one]
  rfl

lemma stayed_mean :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      |(experiment law).mean (d.stayed i) - d.barM i| ≤
        d.rowLoss (R.pwr i) + d.dropLoss (R.pwr i) := by
  filter_upwards [d.mass_A,d.discarded_weight] with i ha hd law hl
  have he := hd law hl
  rw [d.dropped] at he
  have ht := (experiment law).mean_mono fun x => (d.stayed_mem i x).2
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp (ha law hl)).1,he],
    by linarith only [(abs_le.mp (ha law hl)).2,he,ht]⟩

lemma stayed_price :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      d.barM i * (rounds (R.pwr i) * histRate P d.j) ≤
        (experiment law).mean (d.stayed i) * (rounds (R.pwr i) * histRate P d.j) + 1 := by
  have ht := ((d.rowLoss_decay.add d.dropLoss_decay).mul_rounds.right |histRate P d.j|)
  filter_upwards [d.stayed_mean,
    (ht.zero.comp R.pwr_limit).eventually (ge_mem_nhds zero_lt_one)] with i he hb law hl
  change rounds (R.pwr i) * (d.rowLoss (R.pwr i) + d.dropLoss (R.pwr i)) *
    |histRate P d.j| ≤ 1 at hb
  have hm := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he law hl)
    (Nat.cast_nonneg (α := ℝ) (rounds (R.pwr i)))) (abs_nonneg _)).trans hb
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (rounds (R.pwr i))),← abs_mul,← abs_mul] at hm
  linarith only [(abs_le.mp hm).1]


end DeletionWitness

end Subthree.Run
