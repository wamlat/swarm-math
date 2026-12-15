import Subthree.WitnessProductRate

/-! Full mean-square product estimate of Section 39, simultaneously for all partial products. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


theorem mean_square (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ S,
      (law.mean fun v => (d.σ i).mean fun u => (R.columnWeights l i).mean fun y =>
        (d.wave i l S v u y)^2) ≤ d.waveLoss l (R.pwr i) := by
  filter_upwards [d.ready,R.pwr_limit.eventually d.narrow,d.good_rows,d.good_columns l,
    d.missing_means l,d.safe_blocks l] with i hi hn hr hc hm hs law hl S
  apply (law.mean_mono fun v => (d.σ i).mean_except fun u hu =>
    (R.columnWeights l i).mean_mono (d.wave_sq hi hn l S v u hu)).trans
  have ht := Pattern.transfer (d.control hi l).2 (hc law hl)
  simp only [Weights.mean_add,Weights.mean_const,Weights.mean_scale]
  exact add_le_add (add_le_add (add_le_add le_rfl (hr law hl))
    (mul_le_mul_of_nonneg_left (add_le_add hm.2 ht) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left (hs law hl) (sq_nonneg _))


end DeletionWitness

end Subthree.Run
