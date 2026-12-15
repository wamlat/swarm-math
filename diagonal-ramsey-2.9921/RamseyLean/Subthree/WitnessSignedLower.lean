import Subthree.WitnessWeighted

/-! The signed action of the experiment exceeds the history benchmark by a fixed amount per round. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def totalAction (i : ℕ) (x : Outcome R i) (u : R.Row i) :=
  d.rowAction i d.j x u + d.rowAction i (!d.j) x u

lemma color_lower (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      rounds (R.pwr i) * d.expectedGain i l - d.constantLoss - 1 ≤
        d.weighted i law (d.rowAction i l) := by
  have h := (d.conversion_decay l).mul_rounds.add (d.product_decay l)
  filter_upwards [d.ready,d.experiment_lower l,
    (h.zero.comp R.pwr_limit).eventually (ge_mem_nhds zero_lt_one)] with i hi he hg law hl
  change rounds (R.pwr i) * d.conversion l (R.pwr i) + d.productError l (R.pwr i) ≤ 1 at hg
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp (d.profit_approx hi l)).1
    (Nat.cast_nonneg (α := ℝ) (rounds (R.pwr i)))
  change _ ≤ (experiment law).mean (d.rowScore i l)
  linarith only [he law hl,hg,hm]

theorem signed_lower :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      rounds (R.pwr i) * (d.benchmark i + d.ξ) ≤ d.weighted i law (d.totalAction i) := by
  filter_upwards [d.ready,d.color_lower d.j,d.color_lower (!d.j),
    (rounds_limit.comp R.pwr_limit).eventually
      (eventually_ge_atTop ((2*d.constantLoss + 2) / d.ξ))] with i hi ha hb hk law hl
  have ht : 2*d.constantLoss + 2 ≤ rounds (R.pwr i) * d.ξ := (div_le_iff₀ d.pos).mp hk
  have hm := mul_le_mul_of_nonneg_left (d.gain_lower hi)
    (Nat.cast_nonneg (α := ℝ) (rounds (R.pwr i)))
  unfold gainTotal at hm
  unfold totalAction
  rw [d.weighted_add]
  linarith only [hm,ht,ha law hl,hb law hl]


end DeletionWitness

end Subthree.Run
