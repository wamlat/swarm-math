import Subthree.PredictedLists

/-! Finite quantitative observation lemma. One and the same partition
gives the bound for every tuple length. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Ent
open scoped Topology

namespace Observe
variable {W L B : Type} [Fintype W] [DecidableEq W] [Fintype L] [Fintype B]
  {μ : Weights W} {z w : W → W} {f g : W → ℝ}

open Labels
variable {u : W → L → ℝ} {n k : ℕ} {C τ : ℝ} {r : W → W}

def labelCost (n k : ℕ) := log ((k*n^2 + 1 : ℕ) : ℝ)

def errorBound (n k : ℕ) (τ : ℝ) (d : ℕ) :=
  (d:ℝ) * radius τ (labelCost n k) d * capacity n k ^ d

def totalError (μ : Weights W) (z : W → W) (u : W → L → ℝ) (d : ℕ) :=
  ∑ b : Fin d → L, μ.mean (discrepancy μ z u b)

omit [DecidableEq W] in
lemma alphabet (h : Family μ u n k C) :
    log (Fintype.card (Option L)) ≤ labelCost n k := by
  rw [Fintype.card_option,labelCost]
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.add_le_add_right h.size 1

theorem total_error (h : Family μ u n k C) (ho : Optimal μ (readLabel h) τ r z) (d : ℕ) :
    totalError μ z u d ≤ errorBound n k τ d := by
  have ht := μ.mean_mono (restrict_tuples h z d)
  rw [mean_fin,Weights.mean_right] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (capacity_pos h).le d)
  apply (ho.tuples d).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (alphabet h) (Nat.cast_nonneg _)) ho.pos.le) (by norm_num)

def lengthBound (n k : ℕ) (C τ u : ℝ) :=
  (log (1+4*(k:ℝ)) + (u + labelCost n k / τ)) / speed (k*C)

structure Accurate (μ : Weights W) (u : W → L → ℝ) (n k : ℕ) (C τ : ℝ)
    (r z : W → W) : Prop where
  finer : Refines z r
  small : size z ≤ size r + labelCost n k / τ
  fractional : Family μ (estimates μ z u) n k C
  length : μ.mean (fun i => squareLength (estimates μ z u i)) ≤ lengthBound n k C τ (size r)
  errors : ∀ d, totalError μ z u d ≤ errorBound n k τ d

variable [DecidableEq L]

theorem observation (h : Family μ u n k C) (ht : 0 < τ) (r : W → W) :
    ∃ z, Accurate μ u n k C τ r z := by
  obtain ⟨z,ho⟩ := optimum μ (readLabel h) ht r
  have hs := ho.size_bound.trans (add_le_add_right
    (div_le_div_of_nonneg_right (alphabet h) ht.le) (size r))
  refine ⟨z,ho.finer,hs,predicted_family h z,?_,total_error h ho⟩
  have hp := h.width
  have hc := h.constant
  exact (length_cost h z).trans (div_le_div_of_nonneg_right
    (add_le_add_right hs _) (speed_pos (by positivity : 0 < k*C)).le)

end Observe
end Subthree
