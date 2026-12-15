import Subthree.GrowthUnit

/-! The normalization error in the entropy is bounded independently of the growing sample size. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Growth
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t n : ℝ}

open Frob.Residual Frob.Residual.Pivot Rates

variable {x ξ H r : ℝ} {m : ℕ}

lemma unit_identity (hz : 0 < ν.mean g) :
    rowCost ν g = rowCost ν (unit ν g) * ν.mean g + Ent.xlog (ν.mean g) := by
  have he (y) : Ent.xlog (g y) =
      Ent.xlog (unit ν g y) * ν.mean g + unit ν g y * Ent.xlog (ν.mean g) := by
    rw [← Ent.xlog_mul,unit_eq hz]
  unfold rowCost
  simp only [he,Weights.mean_add,Weights.mean_right,unit_mean hz,one_mul]

lemma unit_entropy (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) (exp (a*K)))
    (ha : 0 ≤ a) (hk : 2 ≤ K) (hz : K * |ν.mean g - 1| ≤ 1) :
    rowCost ν (unit ν g) ≤ rowCost ν g + a + 2 := by
  have hp : 0 < ν.mean g := (by norm_num : (0:ℝ) < 1/2).trans_le (near_range hk hz).1
  have hx := unit_bound hg hk hz
  have hm := unit_mean hp
  have h₀ := rowCost_lower ν (g := unit ν g) fun y => (hx y).1
  rw [hm,sub_self] at h₀
  have ht := mul_le_mul_of_nonneg_left (le_abs_self (1-ν.mean g)) h₀
  rw [abs_sub_comm] at ht
  have hu := ht.trans (mul_le_mul_of_nonneg_right (rowCost_cap hx hm) (abs_nonneg _))
  have he := Ent.xlog_line hp.le 0
  rw [exp_zero,zero_mul] at he
  rw [unit_identity hp]
  linarith only [hu,mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ a+1),he,hp]


end Growth

end Subthree
