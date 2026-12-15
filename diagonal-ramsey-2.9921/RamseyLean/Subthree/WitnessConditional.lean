import Subthree.SamplingMark

/-! The conditional mean of the joint weight factors over the independent slot choices, also with one pivot observable inserted. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def productOn (i : ℕ) (l : Bool) (v : Path R i) (u : R.Row i) (y : R.Col i)
    (S : Finset (Round R i)) := Expansion.full S (d.increments i l v u y)

def marked (i : ℕ) (l : Bool) (v : Path R i) (u : R.Row i) (y : R.Col i) (r : Round R i)
    (z : R.Row i → ℝ) :=
  Sampling.block (slots R i) r v (fun t => d.w i t u*d.H i l t y*z t)

lemma product_eq (i : ℕ) (l : Bool) (v : Path R i) (u : R.Row i) (y : R.Col i)
    (S : Finset (Round R i)) :
    d.productOn i l v u y S = ∏ r ∈ S, (slots R i).mean
      (fun b => d.w i (v (index r b)) u * d.H i l (v (index r b)) y) :=
  prod_congr rfl fun r _ => d.block_identity i l r v u y

lemma joint_eq (i : ℕ) (l : Bool) (x : Outcome R i) (u : R.Row i) (y : R.Col i) :
    d.W i x u * d.column i l x y =
      d.goodMass i x.1 u * d.mask i l y * ∏ r, (d.w i (pick x r) u*d.H i l (pick x r) y) := by
  rw [W,column,prod_mul_distrib]
  ring

lemma conditional (i : ℕ) (l : Bool) (v : Path R i) (u : R.Row i) (y : R.Col i) :
    (choices R i).mean (fun a => d.W i (v,a) u * d.column i l (v,a) y) =
      d.goodMass i v u * d.mask i l y * d.whole i l v u y := by
  simp only [d.joint_eq,Weights.mean_scale]
  rw [show d.whole i l v u y = d.productOn i l v u y univ from rfl,d.product_eq]
  exact congrArg (d.goodMass i v u * d.mask i l y * ·) (Coupling.draws_prod (slots R i) (rounds (R.pwr i))
    (fun r b => d.w i (v (index r b)) u * d.H i l (v (index r b)) y))


end DeletionWitness

end Subthree.Run
