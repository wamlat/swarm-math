import Subthree.PredictionGap

/-! A quantitative version of the sparse approximation in §8.
The large entries of the original matrix approximate the entire
second moment matrix of the prediction residual. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Ent
open scoped Topology

namespace Observe
variable {W L B : Type} [Fintype W] [DecidableEq W] [Fintype L] [Fintype B]
  {μ : Weights W} {z w : W → W} {f g : W → ℝ}

open Labels
variable {u : W → L → ℝ} {n k : ℕ} {C τ : ℝ} {r : W → W}

namespace Residual

def part (ω s t : ℝ) := if ω ≤ s then t^2 else 0

lemma scalar (ω : ℝ) (hp : 0 < ω) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s-t-level ω s)^2 ≤ ω*|s-t| + part ω s t + part ω t t := by
  have h₁ := mul_nonneg hp.le (abs_nonneg (s-t))
  by_cases h : ω ≤ s
  · have h₂ : 0 ≤ part ω t t := by unfold part; split <;> positivity
    rw [part,ite_eq_left h,level,ite_eq_left h]
    linarith only [h₁,h₂]
  rw [part,ite_eq_right h,level,ite_eq_right h,sub_zero,add_zero,part]
  split
  · rename_i hq
    have hh : s ≤ t := (not_le.mp h).le.trans hq
    nlinarith only [h₁,mul_nonneg hs (sub_nonneg.mpr hh),sq_nonneg s]
  rename_i hq
  rw [add_zero,← sq_abs,pow_two]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [ht,hs,not_le.mp h,not_le.mp hq]

def error (S T : L → L → ℝ) (ω : ℝ) :=
  ∑ l, ∑ q, (S l q - T l q - level ω (S l q))^2

theorem split {ω : ℝ} (hp : 0 < ω) {S T : L → L → ℝ}
    (hs : ∀ l q, 0 ≤ S l q) (ht : ∀ l q, 0 ≤ T l q) :
    error S T ω ≤ ω*gap S T + exposed S T ω + exposed T T ω := by
  simp only [error,gap,exposed,onSet,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun l _ => sum_le_sum fun q _ => scalar ω hp (hs l q) (ht l q)

omit [DecidableEq W] in
theorem estimate (hf : Family μ u n k C) {v : W → L → ℝ} (hv : Family μ v n k C) :
    let S := joint μ n u u
    let T := joint μ n v v
    let ω := cutoff C C n
    error S T ω ≤ ω * gap S T + 2*shortCost n C C*diagonal T := by
  intro S T ω
  have hp := cutoff_pos hf.constant hf.constant hf.power
  have hs := cost_lt hf.constant hf.constant hf.power
  have h₁ : exposed S T ω ≤ shortCost n C C * diagonal T :=
    hv.sparse (joint_swap μ n u u) (fun l => (hf.degree hf l hs).le)
  have h₂ : exposed T T ω ≤ shortCost n C C * diagonal T :=
    hv.sparse (joint_swap μ n v v) (fun l => (hv.degree hv l hs).le)
  apply (split hp (fun l q => (hf.joint_bound hf l q).1)
    (fun l q => (hv.joint_bound hv l q).1)).trans
  change ω * gap S T + exposed S T ω + exposed T T ω ≤ _
  linarith only [h₁,h₂]

def bound (n k : ℕ) (C τ s : ℝ) :=
  cutoff C C n * (n*errorBound n k τ 2) +
    2*shortCost n C C * (n*lengthBound n k C τ s)

theorem accurate (hf : Family μ u n k C) (ha : Accurate μ u n k C τ r z) :
    let v := estimates μ z u
    error (joint μ n u u) (joint μ n v v) (cutoff C C n) ≤ bound n k C τ (size r) := by
  intro v
  have hp := cutoff_pos hf.constant hf.constant hf.power
  have hs : 0 ≤ shortCost n C C := by
    have h₁ := hf.constant
    have h₂ : 0 ≤ log n := log_nonneg (by exact_mod_cast hf.power)
    have h₃ := speed_pos hf.constant
    unfold shortCost
    positivity
  apply (estimate hf ha.fractional).trans
  unfold bound
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hp.le
    exact (error_second μ z u n).trans
      (mul_le_mul_of_nonneg_left (ha.errors 2) (Nat.cast_nonneg _))
  rw [trace_eq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha.length
    (Nat.cast_nonneg _)) (by positivity)

end Residual
end Observe
end Subthree
