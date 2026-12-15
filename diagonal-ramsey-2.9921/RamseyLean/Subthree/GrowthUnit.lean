import Subthree.GrowthNormalizedCharge

/-! Bounds for a multiplier divided by its near-unit mass. -/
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

def unit (ν : Weights V) (g : V → ℝ) (y : V) := g y / ν.mean g

lemma unit_mean (hz : 0 < ν.mean g) : ν.mean (unit ν g) = 1 := by
  unfold unit
  simp only [div_eq_mul_inv,Weights.mean_right,mul_inv_cancel₀ hz.ne']

lemma unit_eq (hz : 0 < ν.mean g) (y : V) : unit ν g y * ν.mean g = g y :=
  div_mul_cancel₀ _ hz.ne'

lemma unit_bound (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) (exp (a*K))) (hk : 2 ≤ K)
    (hz : K * |ν.mean g - 1| ≤ 1) (y : V) :
    unit ν g y ∈ Set.Icc (0:ℝ) (exp ((a+1)*K)) := by
  have he := (near_range hk hz).1
  have hp : 0 < ν.mean g := by linarith
  have ht := near_div he (g y)
  rw [abs_of_nonneg (hg y).1] at ht
  refine ⟨div_nonneg (hg y).1 hp.le, (le_abs_self _).trans (ht.trans ?_)⟩
  rw [add_mul,one_mul,add_comm,Real.exp_add]
  exact mul_le_mul (by linarith only [Real.add_one_le_exp K,hk]) (hg y).2
    (hg y).1 (exp_pos _).le

lemma rowCost_cap (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) (exp H)) (hz : ν.mean g = 1) :
    rowCost ν g ≤ H := by
  have he (y) : Ent.xlog (g y) ≤ g y * H := by
    rcases (hg y).1.eq_or_lt with h|h
    · rw [← h,Ent.xlog_zero,zero_mul]
    have hx := Real.log_le_log h (hg y).2
    rw [Real.log_exp] at hx
    exact mul_le_mul_of_nonneg_left hx h.le
  have ht := ν.mean_mono he
  rw [Weights.mean_right,hz,one_mul] at ht
  exact ht


end Growth

end Subthree
