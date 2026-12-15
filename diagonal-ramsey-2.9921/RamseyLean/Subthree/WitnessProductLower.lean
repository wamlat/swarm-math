import Subthree.WitnessProductSums

/-! The product lower bound of Section 39 before identifying the conditional expectation over the short clique. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def productError (l : Bool) (n : ℕ) :=
  rounds n * d.linearError l n + rounds n * (rounds n * d.quadError l n) +
    d.remainingError l n

lemma product_decay (l : Bool) : Rapid (d.productError l) :=
  ((d.linear_decay l).mul_rounds.add (d.quad_decay l).mul_rounds.mul_rounds).add
    (d.remaining_decay l)

def profit (i : ℕ) (l : Bool) :=
  (d.σ i).mean fun u => (d.ρ i).mean fun v =>
    (d.K i u v - 1) * d.response i l (d.mask i l) u v

lemma profit_eq (i : ℕ) (l : Bool) :
    d.profit i l = d.weightedResponse i l (d.mask i l) - d.averageResponse i l (d.mask i l) := by
  simp only [profit,sub_mul,one_mul,Weights.mean_sub,weightedResponse,averageResponse]

theorem product_lower (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      rounds (R.pwr i) * d.profit i l - d.constantLoss - d.productError l (R.pwr i) ≤
        d.pathTest i l law (d.mask i l) (d.whole i l) := by
  filter_upwards [d.constant_lower l,d.linear_sum l,d.pair_sum l,d.remaining_lower l]
    with i hc hl hp ht law he
  have hg := d.mask_mem i l
  have hh := add_le_add (add_le_add (add_le_add (hc law) (hl law he _ hg))
    (hp law he _ hg)) (ht law he _ hg)
  rw [d.expand]
  apply le_trans _ hh
  rw [d.profit_eq,productError]
  exact le_of_eq (by ring)


end DeletionWitness

end Subthree.Run
