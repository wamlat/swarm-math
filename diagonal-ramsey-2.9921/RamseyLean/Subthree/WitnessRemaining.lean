import Subthree.ExpansionRoundCost

/-! Section 39. The remainder pays for the negative of one full mean response per pivot. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def remainingError (l : Bool) (n : ℕ) :=
  d.tailError l n + rounds n * d.responseError l n

lemma remaining_decay (l : Bool) : Rapid (d.remainingError l) :=
  (d.tail_decay l).add (d.response_decay l).mul_rounds

theorem remaining_lower (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ g, Pattern.UnitTest g →
      -(rounds (R.pwr i) * d.averageResponse i l g) - d.remainingError l (R.pwr i) ≤
        law.mean (fun v => d.evaluate i l (d.goodMass i v) g (d.tail i l v)) := by
  filter_upwards [d.response_approx l,d.tail_lower l] with i he ht law hl g hg
  apply le_trans _ (ht law hl g hg)
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp (he g hg)).1
    (Nat.cast_nonneg (rounds (R.pwr i)))
  unfold remainingError
  linarith only [hh]


end DeletionWitness

end Subthree.Run
