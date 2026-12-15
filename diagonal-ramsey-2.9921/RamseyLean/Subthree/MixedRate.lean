import Subthree.MixedApprox

/-! Rapid decay of the mixed entry energy along the observation
scheme. The two initial partitions may grow at different rates. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Labels Observe
open scoped Topology

namespace Mixed
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {f : W → L → ℝ} {g : V → L → ℝ}
  {n k m : ℕ} {C D τ : ℝ}

open Rates

def budget (n k m : ℕ) (C D τ a b : ℝ) := √(upper n k m C D τ a b / (n:ℝ)^4)

variable [DecidableEq W] [DecidableEq V] [DecidableEq L]
  {r z : W → W} {s w : V → V}

theorem control (hf : Family μ f n k C) (ha : Accurate μ f n k C τ r z)
    (hb : Accurate ν g n m D τ s w) :
    entryEnergy μ ν (residual μ z f) (estimates ν w g) ≤
      budget n k m C D τ (size r) (size s) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hf.power
  apply le_sqrt_of_sq_le
  rw [le_div_iff₀' (by positivity : 0 < (n:ℝ)^4)]
  simpa only [mul_pow,← pow_mul,show 2*2 = (4:ℕ) from rfl] using mixed_cost hf ha hb

lemma trace_rate (m : ℕ) (D : ℝ) {b : ℕ → ℝ} (hb : Slow b) :
    Rapid (fun n : ℕ => traceBound n m D (penalty n) (b n) / (n:ℝ)^2) := by
  have hc : Slow (fun n => shortCost n D D) := by
    simpa only [shortCost,div_eq_mul_inv] using
      (((Slow.constant D).mul slow_log).add (Slow.constant 5)).mul
        (Slow.constant (speed D)⁻¹)
  apply (hc.mul (length_limit m D hb)).div_nat.congr
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold traceBound
  field_simp

theorem budget_rate (k m : ℕ) (C D : ℝ) {a b : ℕ → ℝ} (ha : Slow a) (hb : Slow b) :
    Rapid (fun n => budget n k m C D (penalty n) (a n) (b n)) := by
  have h₁ := (residual_limit k C ha).right (massBound m D)
  have h₂ := (trace_rate m D hb).const (massBound k C)
  apply Rapid.sqrt
  apply ((h₁.add h₂).const 2).congr
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold upper
  field_simp

end Mixed
end Subthree
