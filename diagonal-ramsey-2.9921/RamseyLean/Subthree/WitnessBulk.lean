import Subthree.WitnessTrim

/-! The bulk lemma of Section 36 with the original one-sided column cutoff. The error tends to zero after multiplication by any fixed logarithmic power. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


def bulkError (l : Bool) (n : ℕ) :=
  d.coreError l n + ((2/R.c)*d.gainBound^2)/(n:ℝ)

lemma bulk_decay (l : Bool) : Rapid (d.bulkError l) :=
  (d.core_decay l).add (Slow.constant _).div_nat

theorem bulk_lower (l : Bool) :
    ∀ᶠ i in U, ∀ g : R.Col i → ℝ, (∀ y, 0 < g y → d.central i l y) →
      (∀ y, g y ∈ Set.Icc (0:ℝ) 1) →
      -d.bulkError l (R.pwr i) ≤ Bulk.score (d.σ i) (R.columnWeights l i)
        ((R.x i).entries l) (d.mass i) g (d.gain i l) := by
  have ht := Bulk.cap_threshold (d.level_degree l) (scale R l) 2
  filter_upwards [d.core_lower l,d.base_cap l,R.matrix_input l,R.pwr_limit.eventually ht]
    with i hl ha hp hc g hs hg
  obtain ⟨hs',hg'⟩ := d.trim_bound hg hs
  have hu := Bulk.capped_score (σ := d.σ i) ha (R.pwr_pos i) hc
    (by have := R.hc; positivity : 0 ≤ 2/R.c) hp.size (d.gain_bound i l) (d.mass_range i) hg
  have hv := hl _ hs' hg'
  unfold trim at hv
  unfold bulkError
  linarith only [hv,hu]


end DeletionWitness

end Subthree.Run
