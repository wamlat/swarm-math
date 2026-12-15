import Subthree.WitnessExperimentScore

/-! Uniform approximation of every partial row product, including the product with one pivot omitted. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def smallProduct (n : ℕ) := rounds n * (d.radius n * exp 1)

lemma smallProduct_nn (n : ℕ) : 0 ≤ d.smallProduct n :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (d.radius_nn _) (exp_pos _).le)

lemma smallProduct_decay : Rapid d.smallProduct :=
  ((d.radius_degree.right (Slow.constant _)).left rounds_slow).rapid (by norm_num)

def rowProduct (i : ℕ) (v : Path R i) (S : Finset (Round R i)) (u : R.Row i) :=
  hit (d.Good i v u) * d.rowOn i v u S

lemma rowProduct_bound (hs : d.Narrow (R.pwr i)) (v : Path R i)
    (S : Finset (Round R i)) (u : R.Row i) :
    |d.rowProduct i v S u - 1| ≤ d.smallProduct (R.pwr i) + hit (¬ d.Good i v u) := by
  unfold rowProduct
  by_cases h : d.Good i v u
  · have hx (r) : |d.blockWeight i r v u-1| ≤ d.radius (R.pwr i) :=
      (h r).trans ((by linarith only [sq_nonneg (eps (R.pwr i))] :
        eps (R.pwr i)^2 ≤ 3*eps (R.pwr i)^2).trans (d.radius_bounds (R.pwr i)).1)
    have hk := (card_le_univ S).trans_eq (Fintype.card_fin _)
    have he := Expansion.product_error hk hs.1 hs.2 hx
    rw [hit_one h,one_mul,hit_zero (not_not.mpr h),add_zero]
    simpa only [Expansion.full,show ∀ b : ℝ, 1+(b-1) = b from fun b => by ring,rowOn,smallProduct] using he
  rw [hit_zero h,zero_mul,zero_sub,abs_neg,abs_one,hit_one h]
  exact le_add_of_nonneg_left (d.smallProduct_nn _)


end DeletionWitness

end Subthree.Run
