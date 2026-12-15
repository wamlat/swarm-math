import Subthree.WitnessExceptions

/-! Section 36. Apply the finite cosine calculation on the central columns of either graph matrix. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


def rowCost (n : ℕ) := log d.ξ⁻¹ + logRestriction d.exponent n

lemma rowCost_slow : Slow d.rowCost :=
  (Slow.constant _).add (slow_restriction _)

def charge (l : Bool) (n : ℕ) :=
  Bulk.total (s.price l) R.δ R.c (d.rowCost n) d.ξ d.width (d.allowance l) (eps n)

lemma charge_decay (l : Bool) : Rapid (d.charge l) :=
  Bulk.total_rapid d.rowCost_slow _ _ _ _ _ _

lemma mass_lower (hi : d.Ready i) : d.ξ ≤ (d.σ i).mean (d.mass i) := by
  rw [← (d.σ i).mean_const d.ξ]
  exact (d.σ i).mean_except (d.high hi)

theorem centered_lower (l : Bool) :
    ∀ᶠ i in U, ∀ g, d.Supported i l g → (∀ y, g y ∈ Set.Icc (0:ℝ) 1) →
      -d.charge l (R.pwr i) ≤ Bulk.score (d.σ i) (R.columnWeights l i)
        ((R.x i).entries l) (d.mass i) g (d.fluct i l) := by
  filter_upwards [d.ready,R.matrix_input l,d.approximation l,d.exceptions l]
    with i hi ht hq hx g hg hg'
  obtain ⟨hk,z,hz⟩ := hq
  have hn := Nat.cast_pos.mp (R.pwr_pos i)
  exact Bulk.quadratic ht hi.restricted.1 (d.mass_range i) d.pos (d.mass_lower hi) hg'
    ⟨eps_pos hn,eps_le hn⟩ (zero_le_one.trans hk) hz (hx g hg _ hk)


end DeletionWitness

end Subthree.Run
