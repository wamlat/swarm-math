import Subthree.WitnessDebt

/-! Averaging leaves just the exact main contribution and a rapidly vanishing error. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma tollError_decay (l : Bool) : Rapid (d.tollError l) := by
  have h := ((d.cubic_degree.weaken (by norm_num : -(6/100:ℝ) ≤ -(2/100))).add d.linear_degree).right (d.price_slow l)
  have he := (eps_degree 15).left (d.price_slow l)
  have ht : ∀ n, √(eps n ^ 30) = eps n ^ 15 := by
    intro n
    have ha : 0 ≤ eps n := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [show (30:ℕ) = 15*2 by decide,pow_mul,Real.sqrt_sq (by positivity)]
  unfold tollError
  simp only [ht]
  exact (h.rapid (by norm_num)).add ((he.left (coarse_slow _)).rapid (by norm_num))

theorem toll_mean (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ g, Pattern.UnitTest g →
      law.mean (d.toll i l g) ≤ d.tollError l (R.pwr i) +
        rounds (R.pwr i) * d.debt i l g := by
  filter_upwards [d.ready,d.good_columns l] with i hi hc law hl g hg
  have hp := (d.control hi l).2
  have hq := Pattern.negative_bad hp (hc law hl)
  apply (law.mean_mono (d.pay_for_one i l g hg)).trans
  rw [Weights.mean_add,Weights.mean_const,Weights.mean_add,Weights.mean_const,Weights.mean_scale]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Pattern.negative_mean hp)
    (add_nonneg (d.cubic_nn _) (d.linearCost_nn _)))
    (mul_le_mul_of_nonneg_left hq (coarseCost_nn _))) le_rfl


end DeletionWitness

end Subthree.Run
