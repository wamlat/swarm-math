import Subthree.WitnessExpansion

/-! Sum the lower bounds over rounds and off-diagonal pairs. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma linear_sum (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ g, Pattern.UnitTest g →
      rounds (R.pwr i) * (d.weightedResponse i l g - d.linearError l (R.pwr i)) ≤
        ∑ r, d.pathTest i l law g (d.blockInc i l r) := by
  filter_upwards [d.ready,d.linear_lower l] with i hi ht law hl g hg
  have h := sum_le_sum (s := univ) fun r _ => ht law hl g hg r
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,d.gain_eq hi] at h
  exact h

lemma pair_sum (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ g, Pattern.UnitTest g →
      -(rounds (R.pwr i) * (rounds (R.pwr i) * d.quadError l (R.pwr i))) ≤
        (∑ r, ∑ t ∈ univ.erase r,
          d.pathTest i l law (d.centralMask i l g) (d.productPair i l r t)) * (1/2) := by
  filter_upwards [d.productPair_lower l] with i ht law hl g hg
  exact Expansion.sum_pairs _ (abs_nonneg _) (ht law hl g hg)


end DeletionWitness

end Subthree.Run
