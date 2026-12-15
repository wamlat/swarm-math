import Subthree.WitnessConditional

/-! Conditional products with one distinguished pivot, and the corresponding row-only mean. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma conditional_marked (i : ℕ) (l : Bool) (v : Path R i) (u : R.Row i) (y : R.Col i)
    (r : Round R i) (z : R.Row i → ℝ) :
    (choices R i).mean (fun a =>
      d.W i (v,a) u * d.column i l (v,a) y * z (pick (v,a) r)) =
      d.goodMass i v u * d.mask i l y * (d.marked i l v u y r z *
        d.productOn i l v u y (univ.erase r)) := by
  simp only [d.joint_eq,mul_assoc,Weights.mean_scale]
  rw [d.product_eq]
  have ht := draws_mark (slots R i)
    (fun t b => d.w i (v (index t b)) u * d.H i l (v (index t b)) y)
      (fun b => z (v (index r b))) r
  exact congrArg (d.goodMass i v u * ·) (congrArg (d.mask i l y * ·) ht)

def rowOn (i : ℕ) (v : Path R i) (u : R.Row i) (S : Finset (Round R i)) :=
  ∏ r ∈ S, d.blockWeight i r v u

lemma conditional_row (i : ℕ) (v : Path R i) (u : R.Row i) :
    (choices R i).mean (fun a => d.W i (v,a) u) =
      d.goodMass i v u * d.rowOn i v u univ := by
  simp only [W,Weights.mean_scale]
  exact congrArg (d.goodMass i v u * ·) (Coupling.draws_prod (slots R i) (rounds (R.pwr i))
    (fun r b => d.w i (v (index r b)) u))


end DeletionWitness

end Subthree.Run
