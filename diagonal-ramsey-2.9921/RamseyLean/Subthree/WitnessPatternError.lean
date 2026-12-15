import Subthree.WitnessToll

/-! After the cost of selecting a pattern, the loss still decays faster than every inverse logarithmic power. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def bitRate (l : Bool) (n : ℕ) :=
  Ent.logBound (s.price l) R.δ (d.rowCost n) + bitCost n

def patternError (l : Bool) (n : ℕ) :=
  2 * (scale R l * (d.bitRate l n * d.meanAllowance n + d.ceiling n / n))

lemma bitRate_degree (l : Bool) : Degree (d.bitRate l) (1/20) :=
  ((d.rowCost_slow.degree.logBound le_rfl _ _).weaken (by norm_num)).add bitCost_degree

lemma pattern_decay (l : Bool) : Rapid (d.patternError l) :=
  ((((d.bitRate_degree l).mul d.allowance_degree).rapid (by norm_num)).add
    d.ceiling_slow.div_nat |>.const (scale R l)).const 2

def bitLoss (i : ℕ) (l : Bool) (v : Path R i) :=
  2 * (scale R l * (d.bitRate l (R.pwr i) *
    (R.columnWeights l i).mean (d.tailBound i l v) + d.ceiling (R.pwr i) / R.pwr i))

lemma bit_positive (l : Bool) :
    ∀ᶠ i in U, 0 < scale R l ∧ 0 ≤ d.bitRate l (R.pwr i) := by
  filter_upwards [d.ready,R.matrix_input l] with i hi h
  have ht := h.tests.upper hi.restricted.1 (r := fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩)
  exact ⟨ht.pos,add_nonneg ht.nn (bitCost_nn (Nat.cast_pos.mp (R.pwr_pos i)))⟩


end DeletionWitness

end Subthree.Run
