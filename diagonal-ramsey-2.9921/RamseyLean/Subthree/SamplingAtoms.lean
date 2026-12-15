import Subthree.SamplingDegree

/-! Absorb the pivot restriction and the growing clique budget in the exponential row atom estimate. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

lemma atom_cost {q h r : ℝ} (hd : 0 < d) (hk : h + log 2 + k*log d⁻¹ ≤ q/2 * r) :
    exp h * (2*exp (-q*r)) ≤ d^k * exp (-(q/2)*r) := by
  have he : d^k = exp (k*log d) := by rw [Real.exp_nat_mul,Real.exp_log hd]
  conv_lhs => rw [← Real.exp_log (by norm_num : 0 < (2:ℝ)),← exp_add,← exp_add]
  rw [he,← exp_add,Real.exp_le_exp]
  rw [Real.log_inv] at hk
  linarith only [hk]

lemma atom_reserve {H : ℕ → ℝ} (hh : Rates.Degree H (1/2)) (hc : 0 < c) (D : ℝ) :
    ∀ᶠ n in atTop, H n + log 2 + (Rates.drawsCount n:ℝ)*D ≤ c*n := by
  have ht := (hh.plus (by norm_num) (log 2)).add
    ((Rates.draws_degree.right (Rates.Slow.constant D)).weaken (by norm_num))
  filter_upwards [(ht.div_nat.zero (by norm_num)).eventually (ge_mem_nhds hc),
    eventually_gt_atTop (0:ℕ)] with n h hn
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp h


end Sampling

end Subthree
