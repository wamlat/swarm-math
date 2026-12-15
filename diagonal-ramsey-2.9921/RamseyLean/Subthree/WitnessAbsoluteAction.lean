import Subthree.WitnessSignedLower

/-! Bound the absolute action using both positive excesses and the signed action. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def absAction (i : ℕ) (x : Outcome R i) (u : R.Row i) :=
  |d.rowAction i d.j x u| + |d.rowAction i (!d.j) x u|

def overBoth (i : ℕ) (x : Outcome R i) (u : R.Row i) :=
  d.over i d.j x u + d.over i (!d.j) x u

def capBoth := d.capAction d.j + d.capAction (!d.j)

lemma capBoth_nn : 0 ≤ d.capBoth := add_nonneg (d.capAction_nn _) (d.capAction_nn _)

lemma absAction_nn (i : ℕ) (x : Outcome R i) (u : R.Row i) : 0 ≤ d.absAction i x u :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma overBoth_nn (i : ℕ) (x : Outcome R i) (u : R.Row i) : 0 ≤ d.overBoth i x u :=
  add_nonneg (le_max_right _ _) (le_max_right _ _)

lemma cost_point (i : ℕ) (x : Outcome R i) (u : R.Row i) :
    d.absAction i x u + d.totalAction i x u ≤
      2 * d.capBoth * rounds (R.pwr i) + 2 * d.overBoth i x u := by
  have h (l : Bool) : |d.rowAction i l x u| + d.rowAction i l x u ≤
      2 * d.capAction l * rounds (R.pwr i) + 2 * d.over i l x u := by
    have h₁ : d.rowAction i l x u - d.capAction l * rounds (R.pwr i) ≤ d.over i l x u :=
      le_max_left _ _
    have h₂ : 0 ≤ d.over i l x u := le_max_right _ _
    rw [← le_sub_iff_add_le,abs_le]
    constructor
    · linarith only [h₂,mul_nonneg (d.capAction_nn l)
        (Nat.cast_nonneg (α := ℝ) (rounds (R.pwr i)))]
    · linarith only [h₁]
  unfold absAction totalAction capBoth overBoth
  linarith only [h d.j,h (!d.j)]

lemma overBoth_le :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → d.weighted i law (d.overBoth i) ≤ 1 := by
  filter_upwards [d.action_excess d.j,d.action_excess (!d.j),
    (d.actionLoss_decay.zero.comp R.pwr_limit).eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i ha hb ht law hl
  change d.actionLoss (R.pwr i) ≤ 1/2 at ht
  unfold overBoth
  rw [d.weighted_add]
  linarith only [ha law hl,hb law hl,ht]


end DeletionWitness

end Subthree.Run
