import Subthree.WitnessLinearLower

/-! Lower bound for a central pair with the same row cutoff as in the product. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def quadError (l : Bool) (n : ℕ) := |d.pairCost l n + d.rowError l 2 n|

lemma quad_decay (l : Bool) : Rapid (d.quadError l) :=
  ((d.pairCost_decay l).add (d.rowError_decay l 2)).abs

def centralMask (i : ℕ) (l : Bool) (g : R.Col i → ℝ) (y : R.Col i) :=
  g y * hit (d.central i l y)

lemma centralMask_mem (i : ℕ) (l : Bool) {g : R.Col i → ℝ} (hg : Pattern.UnitTest g) :
    Pattern.UnitTest (d.centralMask i l g) ∧ ∀ y, 0 < d.centralMask i l g y → d.central i l y := by
  refine ⟨fun y => ⟨mul_nonneg (hg y).1 (hit_mem _).1,
    (mul_le_of_le_one_right (hg y).1 (hit_mem _).2).trans (hg y).2⟩,?_⟩
  intro y hy
  by_contra he
  rw [centralMask,hit_zero he,mul_zero] at hy
  exact lt_irrefl _ hy

def productPair (i : ℕ) (l : Bool) (r t : Round R i) (v : Path R i) (u : R.Row i) (y : R.Col i) :=
  d.blockInc i l r v u y * d.blockInc i l t v u y

theorem productPair_lower (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ g, Pattern.UnitTest g →
      ∀ r t : Round R i, r ≠ t →
      -d.quadError l (R.pwr i) ≤ law.mean (fun v =>
        d.evaluate i l (d.goodMass i v) (d.centralMask i l g) (d.productPair i l r t v)) := by
  filter_upwards [d.ready,d.exclude_rows l,d.pair_lower l] with i hi he hp law hl g hg r t hrt
  obtain ⟨ha,hb⟩ := d.centralMask_mem i l hg
  have hh := he law hl _ ha 2 (d.productPair i l r t) (fun v =>
    d.controls_more l (d.controls_linear hi l t v) r v)
  have hm := hp law hl _ hb ha r t hrt
  unfold productPair at hh ⊢
  unfold quadError
  apply (neg_le_neg (le_abs_self _)).trans
  linarith only [hh,hm]


end DeletionWitness

end Subthree.Run
