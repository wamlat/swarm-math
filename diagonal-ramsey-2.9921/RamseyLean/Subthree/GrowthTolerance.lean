import Subthree.WitnessActionExcess

/-! The uniform neighborhood approximation has quarter-power decay before the factorization price. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ} {a b : ℝ}

lemma tolerance_degree : Degree Subthree.tolerance (-(1/4)) := by
  have he : Subthree.tolerance = fun n : ℕ => (n:ℝ)^(-(1/4:ℝ)) := by
    funext n
    unfold Subthree.tolerance
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one,one_div,Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_neg (Nat.cast_nonneg _)]
    norm_num
  rw [he]
  exact Degree.rpow _

def deviationCost (c : ℝ) (n : ℕ) :=
  (1/c)*(Subthree.tolerance n/c)+Subthree.tolerance n/c

lemma deviation_degree (c : ℝ) : Degree (deviationCost c) (-(1/4)) :=
  ((tolerance_degree.div c).scale _).add (tolerance_degree.div c)


end Rates

end Subthree
