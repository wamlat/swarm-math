import Subthree.WitnessDiscard

/-! A one-sided bound on the discarded signed action suffices, even when the lower tail is large. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma loss_point (i : ℕ) (x : Outcome R i) (u : R.Row i) :
    d.totalAction i x u ≤ d.keep i x u * d.totalAction i x u +
      d.capBoth * rounds (R.pwr i) * d.dropWeight i x u + d.overBoth i x u := by
  have h := mul_le_mul_of_nonneg_left (d.totalAction_le i x u) (d.drop_mem i x u).1
  have ht := mul_le_of_le_one_left (d.overBoth_nn i x u) (d.drop_mem i x u).2
  have hw : d.keep i x u + d.dropWeight i x u = 1 := by unfold dropWeight; ring
  have he := congrArg (fun z => z * d.totalAction i x u) hw
  linarith only [h,ht,he]

def savedAction (i : ℕ) (x : Outcome R i) (u : R.Row i) :=
  d.keep i x u * d.totalAction i x u

theorem saved_lower :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      rounds (R.pwr i) * (d.benchmark i + d.ξ) ≤
        d.weighted i law (d.savedAction i) + 2 := by
  filter_upwards [d.signed_lower,d.discarded_weight,d.overBoth_le,
    ((d.dropLoss_decay.mul_rounds.const d.capBoth).zero.comp R.pwr_limit).eventually
      (ge_mem_nhds zero_lt_one)] with i hs hd ho he law hl
  have ht := d.weighted_mono i law (d.loss_point i)
  rw [d.weighted_add,d.weighted_add,d.weighted_scale] at ht
  have hc := d.capBoth_nn
  have hx := mul_le_mul_of_nonneg_left (hd law hl)
    (show 0 ≤ d.capBoth * rounds (R.pwr i) by positivity)
  change d.capBoth * (rounds (R.pwr i) * d.dropLoss (R.pwr i)) ≤ 1 at he
  unfold savedAction
  linarith only [ht,hx,he,ho law hl,hs law hl]


end DeletionWitness

end Subthree.Run
