import Subthree.WitnessIncrement

/-! The weighted increment splits exactly into the error in the block weight and the part of the bias retained by the row. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma weighted_increment (hi : d.Ready i) (l : Bool) (r : Round R i) (v : Path R i)
    (u : R.Row i) (hu : 0 < (d.σ i).mass u) (y : R.Col i) :
    d.mass i u * d.blockInc i l r v u y =
      d.mass i u * (d.blockWeight i r v u - 1) + d.portion i l (d.K i u) r v y := by
  unfold blockInc blockTerm blockWeight portion Sampling.block Sampling.factors increment
    Sampling.term H columnFactor
  have he (x : R.Row i) :
      d.mass i u * (d.w i x u * (1 + R.bias d.j d.t l i x y) - 1) =
      d.mass i u * (d.w i x u - 1) + d.K i u x * R.bias d.j d.t l i x y := by
    rw [← d.mass_w hi x u hu]
    ring
  simp_rw [← Weights.mean_scale (slots R i) (d.mass i u),he]
  rw [Weights.mean_add,Weights.mean_scale,Weights.mean_sub,Weights.mean_const]

lemma mass_error (i : ℕ) {v : Path R i} {u : R.Row i} (hg : d.Good i v u)
    (r : Round R i) :
    |d.mass i u * (d.blockWeight i r v u - 1)| ≤ eps (R.pwr i)^2 := by
  rw [abs_mul,abs_of_nonneg (d.mass_range i u).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (d.mass_range i u).2).trans (hg r)


end DeletionWitness

end Subthree.Run
