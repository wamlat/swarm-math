import Subthree.WitnessJointCharge

/-! At a supported row the clipped and original tests coincide on safe triples. Elsewhere use the entry bound. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma restore_point (i : ℕ) (l : Bool) (v : Path R i) (u : R.Row i) (y : R.Col i)
    (hu : 0 < (d.σ i).mass u) (g : R.Col i → ℝ) (hg : Pattern.UnitTest g)
    (hb : |(R.x i).entries l u y| ≤ 2/R.c * R.pwr i) :
    Sampling.weight ((R.x i).entries l) (fun _ => 1) g u y * d.clipped i l v u y -
      Sampling.weight ((R.x i).entries l) (d.goodMass i v) g u y * d.tail i l v u y ≤
        d.jointCost (R.pwr i) * hit (¬ d.Safe i l v u y) := by
  unfold Sampling.weight clipped
  by_cases hs : d.Safe i l v u y
  · rw [hit_zero (not_not.mpr hs),mul_zero,and_iff_right hu,and_iff_left hs,goodMass]
    exact le_of_eq (by ring)
  rw [hit_zero (fun h => hs h.2.2),zero_mul,mul_zero,zero_sub,hit_one hs,mul_one]
  apply (neg_le_abs _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (d.goodMass_mem i v u).1,abs_of_nonneg (hg y).1]
  have hm := (mul_le_of_le_one_left (hg y).1 (d.goodMass_mem i v u).2).trans (hg y).2
  have hc := R.hc
  exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hm).trans hb)
    (d.extreme_tail i l v u y) (abs_nonneg _) (by positivity)


end DeletionWitness

end Subthree.Run
