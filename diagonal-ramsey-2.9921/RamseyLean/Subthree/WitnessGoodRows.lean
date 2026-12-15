import Subthree.SamplingRiskScale

/-! The expected mass of rows failing the weight test in at least one block is at most epsilon to the thirtieth power. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def blockWeight (i : ℕ) (r : Round R i) (v : Path R i) (u : R.Row i) :=
  Sampling.block (slots R i) r v (fun x => d.w i x u)

def Good (i : ℕ) (v : Path R i) (u : R.Row i) :=
  ∀ r, |d.blockWeight i r v u - 1| ≤ eps (R.pwr i)^2

theorem good_rows :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      risk law (d.σ i) (fun v u => ¬d.Good i v u) ≤ eps (R.pwr i)^30 := by
  have hs := risk_scale (inv_pos.mpr d.pos) (sq_pos_of_pos d.pos)
  filter_upwards [d.ready,R.pwr_limit.eventually hs] with i hi h law hl
  have hn := Nat.cast_pos.mp (R.pwr_pos i)
  refine le_trans ?_ h
  apply all_blocks (k := rounds (R.pwr i)) (X := fun u x => d.w i x u)
    (z := fun _ => 1) hl.process (blockSize_pos hn) (eps_pos hn) (inv_pos.mpr d.pos)
  · exact fun u v => (abs_of_nonneg (d.w_range i v u).1).trans_le (d.w_range i v u).2
  exact fun τ hτ => d.row_energy hi (d.nearby hτ)


end DeletionWitness

end Subthree.Run
