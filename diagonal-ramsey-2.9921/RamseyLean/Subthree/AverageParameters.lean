import Subthree.AverageViolation

/-! The tuple length is chosen before its probability bound, and the stability tolerance afterwards. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

lemma length (hd : 0 ≤ D) (he : 0 < ε) (hm : 0 < M) :
    ∃ k : ℕ, D^k < (ε/M)*(D+ε)^k := by
  have hp := add_pos_of_nonneg_of_pos hd he
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hd hp.le)
    ((div_lt_one hp).mpr (lt_add_of_pos_right D he))
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (div_pos he hm))).exists
  rw [div_pow,div_lt_iff₀ (pow_pos hp _)] at hk
  exact ⟨k,hk⟩

lemma tolerance (hk : D^k < (ε/M)*(D+ε)^k) (a : ℝ) :
    ∃ d : ℝ, ∃ n : ℕ, 0 < d ∧ M^2 < n*d^2 ∧
      D^k + k*M^k*d/a < (ε/M)*(D+ε)^k := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := ((hx.const_mul (k*M^k)).div_const a).const_add (D^k)
  rw [mul_zero,zero_div,add_zero] at ht
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hh⟩ := (hp.and (ht.eventually (gt_mem_nhds hk))).exists
  obtain ⟨n,hn⟩ := exists_nat_gt (M^2/d^2)
  exact ⟨d,n,hd,(div_lt_iff₀ (by positivity)).mp hn,hh⟩

end Averaging

end Subthree
