import Subthree.BulkMissing

/-! The column mass excluded in Section 36 tends to zero with an explicit power bound for use in the clique product. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


lemma base_small (l : Bool) :
    ∀ᶠ i in U, (R.columnWeights l i).mean (fun y => |d.base i l y|) ≤ eps (R.pwr i)^49 ∧
      ∀ g : R.Col i → ℝ, (∀ y, g y ≤ 1) → (∀ y, d.central i l y → g y ≤ 0) →
        (R.columnWeights l i).mean g ≤ eps (R.pwr i)^45 := by
  have h := (((d.level_degree l).plus (by norm_num) 1).scale (scale R l)).scale 2
  filter_upwards [d.base_cap l,R.pwr_limit.eventually (Bulk.threshold h (by decide : 49 < 50))]
    with i hi hb
  have hn := R.pwr_pos i
  exact ⟨le_of_mul_le_mul_left ((hi.abs_mean hn).trans hb) hn,fun _ hg hs =>
    hi.missing hn (eps_pos (Nat.cast_pos.mp hn)) hb hg hs⟩


end DeletionWitness

end Subthree.Run
