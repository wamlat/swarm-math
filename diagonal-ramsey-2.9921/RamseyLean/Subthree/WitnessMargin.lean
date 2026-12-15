import Subthree.WitnessTwoPrices

/-! The logarithmic density cost is eventually dominated by the remaining gap times the number of rounds. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma cost_le_ell (n : ℕ) : d.rowCost n ≤ d.rowCoefficient * ell n := by
  rw [rowCost,rowCoefficient,add_mul]
  exact add_le_add ((le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _) (ell_one n)))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _))

lemma gap_dominates (C : ℝ) :
    ∀ᶠ i in U, 2 * d.rowCost (R.pwr i) + C < rounds (R.pwr i) * (d.ξ/2) := by
  have hp : 0 < d.ξ/2 := half_pos d.pos
  have ht := ell_limit.comp R.pwr_limit
  filter_upwards [ht.eventually (eventually_gt_atTop C),ht.eventually
    (eventually_ge_atTop ((2*d.rowCoefficient+1)/(d.ξ/2)))] with i ha hb
  change C < ell (R.pwr i) at ha
  have he : 2*d.rowCoefficient + 1 ≤ ell (R.pwr i) * (d.ξ/2) := (div_le_iff₀ hp).mp hb
  linarith only [ha,mul_le_mul_of_nonneg_left he (ell_pos (R.pwr i)).le,
    mul_le_mul_of_nonneg_right (rounds_range (R.pwr i)).1 hp.le,d.cost_le_ell (R.pwr i)]

theorem earned_upper :
    ∃ C : ℝ, ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      d.weighted i law (d.earned i) ≤ rounds (R.pwr i) * (d.benchmark i + d.ξ/2) +
        2 * d.rowCost (R.pwr i) + C := by
  obtain ⟨C,hc⟩ := d.two_prices
  refine ⟨C+5,?_⟩
  filter_upwards [d.mean_budget,hc,d.row_entropy_upper,
    (d.rowEntropy_decay.zero.comp R.pwr_limit).eventually (ge_mem_nhds zero_lt_one)]
    with i hm hp hr he law hl
  change d.rowEntropyError (R.pwr i) ≤ 1 at he
  unfold benchmark
  linarith only [hm law hl,hp law hl,hr law hl,he]


end DeletionWitness

end Subthree.Run
