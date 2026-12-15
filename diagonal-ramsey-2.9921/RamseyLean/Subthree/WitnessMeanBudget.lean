import Subthree.WitnessStayedPrice

/-! Average the continuation bound over supported paths and all choices of the sampled clique. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma path_budget {x : Outcome R i} (hi : d.Ready i) (hn : 16 ≤ (R.pwr i:ℝ))
    (hk : 2 ≤ (rounds (R.pwr i):ℝ)) (hc : R.clique d.j i (pick x)) :
    (d.σ i).mean (fun u => d.W i x u * d.earned i x u) ≤ d.rowEntropy i x + 3 +
      d.columnBill i true x + d.columnBill i false x -
      d.stayed i x * (rounds (R.pwr i) * histRate P d.j) + d.A i x * d.rowCost (R.pwr i) := by
  have ht := d.hist_budget hi hn hk hc
  have hw : 0 ≤ d.rowCost (R.pwr i) := hi.restricted.1.nn
  unfold histCost at ht
  unfold columnBill
  linarith only [ht,mul_le_mul_of_nonneg_right (d.stayed_mem i x).2 hw]

lemma mean_budget :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      d.weighted i law (d.earned i) ≤
        (experiment law).mean (d.rowEntropy i) + 4 +
        (experiment law).mean (d.columnBill i true) + (experiment law).mean (d.columnBill i false) -
        d.barM i * (rounds (R.pwr i) * histRate P d.j) + 2 * d.rowCost (R.pwr i) := by
  filter_upwards [d.ready,d.stayed_price,d.A_le,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp R.pwr_limit).eventually (eventually_ge_atTop 16),
    (rounds_limit.comp R.pwr_limit).eventually (eventually_ge_atTop 2)]
    with i hi hp ha hn hk law hl
  have he := (experiment law).mean_except fun x hx =>
    d.path_budget hi hn hk (d.picked_clique hl x hx)
  simp only [Weights.mean_add,Weights.mean_sub,Weights.mean_const,Weights.mean_right] at he
  have hw : 0 ≤ d.rowCost (R.pwr i) := hi.restricted.1.nn
  unfold weighted
  linarith only [he,hp law hl,mul_le_mul_of_nonneg_right (ha law hl) hw]


end DeletionWitness

end Subthree.Run
