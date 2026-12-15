import Subthree.WitnessSmallIncrement

/-! The Section 36 square supplies the sign of the pair term in the sampled product expansion. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def pairCost (l : Bool) (n : ℕ) := d.bulkError l n + d.pairError l n

lemma pairCost_decay (l : Bool) : Rapid (d.pairCost l) :=
  (d.bulk_decay l).add (d.pair_decay l)

theorem pair_lower (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      ∀ g : R.Col i → ℝ, (∀ y, 0 < g y → d.central i l y) →
      (∀ y, g y ∈ Set.Icc (0:ℝ) 1) → ∀ r t : Round R i, r ≠ t →
      -d.pairCost l (R.pwr i) ≤
        law.mean (fun v => d.evaluate i l (d.mass i) g (fun u y =>
          d.blockInc i l r v u y * d.blockInc i l t v u y)) := by
  filter_upwards [d.compare_pair l,d.bulk_lower l] with i ht hb law hl g hg h r t hrt
  have ha := ht law hl (d.mass i) g (fun u =>
    (abs_of_nonneg (d.mass_range i u).1).trans_le (d.mass_range i u).2)
    (fun y => (abs_of_nonneg (h y).1).trans_le (h y).2) r t hrt
  unfold pairCost
  linarith only [(abs_le.mp ha).1,hb g hg h]


end DeletionWitness

end Subthree.Run
