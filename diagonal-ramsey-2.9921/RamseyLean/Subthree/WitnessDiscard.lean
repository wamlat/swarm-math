import Subthree.WitnessRetained

/-! The total discarded weight decays faster than every inverse power of the logarithm. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def dropLoss (n : ℕ) :=
  rounds n * (d.absLoss true n + d.absLoss false n) +
    eps n * (d.costCoefficient * rounds n)

lemma dropLoss_decay : Rapid d.dropLoss := by
  have h := (((eps_degree 1).rapid (by norm_num)).mul_rounds.const d.costCoefficient)
  have ht := ((d.absLoss_decay true).add (d.absLoss_decay false)).mul_rounds.add h
  apply ht.congr
  exact Eventually.of_forall fun n => by unfold dropLoss; ring

theorem discarded_weight :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      d.weighted i law (d.dropWeight i) ≤ d.dropLoss (R.pwr i) := by
  filter_upwards [d.mass_absolute true,d.mass_absolute false,d.action_absolute]
    with i ha hb hc law hl
  apply (d.weighted_mono i law (d.drop_point i)).trans
  rw [d.weighted_add,d.weighted_scale,d.weighted_scale,d.weighted_add,
    d.weighted_tuple,d.weighted_tuple]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (ha law hl) (hb law hl))
    (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left (hc law hl)
      (eps_pos (Nat.cast_pos.mp (R.pwr_pos i))).le)


end DeletionWitness

end Subthree.Run
