import Subthree.GrowthNormalized

/-! The normalization and finite-power errors together cost a constant in expectation. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def net (i : ℕ) (x : Outcome R i) (u : R.Row i) :=
  d.totalAction i x u - 2/rounds (R.pwr i) * d.absAction i x u - 16

def earned (i : ℕ) (x : Outcome R i) (u : R.Row i) :=
  d.keep i x u * d.net i x u

lemma saved_le (i : ℕ) (x : Outcome R i) (u : R.Row i) :
    d.savedAction i x u ≤ d.earned i x u + 2/rounds (R.pwr i) * d.absAction i x u + 16 := by
  have h := mul_le_of_le_one_left (show 0 ≤ 2/rounds (R.pwr i) * d.absAction i x u + 16 by
    have ht := d.absAction_nn i x u
    positivity) (show d.keep i x u ≤ 1 from (hit_mem _).2)
  unfold savedAction earned net
  linarith only [h]

def normalizationCost := 2*d.costCoefficient + 34

theorem earned_lower :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      rounds (R.pwr i) * (d.benchmark i + d.ξ) ≤
        d.weighted i law (d.earned i) + d.normalizationCost := by
  filter_upwards [d.saved_lower,d.action_absolute,d.A_le] with i hs ha hm law hl
  have ht := d.weighted_mono i law (d.saved_le i)
  rw [d.weighted_add,d.weighted_add,d.weighted_scale,d.weighted_const] at ht
  have hk : 0 < (rounds (R.pwr i):ℝ) := Nat.cast_pos.mpr (rounds_pos _)
  have hw := mul_le_mul_of_nonneg_left (ha law hl)
    (show 0 ≤ 2/(rounds (R.pwr i):ℝ) by positivity)
  rw [show 2/rounds (R.pwr i) * (d.costCoefficient * rounds (R.pwr i)) =
    2*d.costCoefficient by field_simp] at hw
  unfold normalizationCost
  linarith only [hs law hl,ht,hw,hm law hl]


end DeletionWitness

end Subthree.Run
