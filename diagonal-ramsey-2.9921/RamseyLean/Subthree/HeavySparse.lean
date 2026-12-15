import Subthree.HeavyPairs

/-! For conditional lists the sparse matrix bound controls the whole heavy mass at order two, including repeats. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

lemma pair_exposed (μ : Weights W) (u : W → L → ℝ) {a : ℝ}
    (ha : a ≤ (n:ℝ) * barrier n 2) :
    (n:ℝ)^2 * massOf μ u (large μ u n 2 (fun _ _ => True)) ≤
      exposed (joint μ n u u) (joint μ n u u) a := by
  rw [massOf,large,sum_filter,sum_tuples,sum_tuples,Fintype.sum_unique,exposed,onSet,mul_sum]
  apply sum_le_sum
  intro l _
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  simp only [frequency,pair_monomial]
  split
  · rename_i h
    have hx : a ≤ joint μ n u u l q := ha.trans (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _))
    rw [ite_eq_left hx,joint,mul_pow]
  rw [mul_zero]
  split <;> positivity

variable [DecidableEq W] {z r : W → W} {τ b : ℝ}

lemma pair_trace (h : Accurate μ u n k C τ r z)
    (hc : cutoff C C n ≤ (n:ℝ) * barrier n 2) (hb : size r ≤ b) :
    let v := estimates μ z u
    massOf μ v (large μ v n 2 (fun _ _ => True)) ≤ Mixed.traceBound n k C τ b / (n:ℝ)^2 := by
  intro v
  have hf := h.fractional
  have hn := hf.power
  apply (le_div_iff₀' (by positivity)).mpr
  apply (pair_exposed μ v hc).trans
  apply (Mixed.exposed_cost hf h).trans
  have hp := hf.constant
  have hs := speed_pos hp
  have hl := Rates.log_nn n
  have hq : 0 ≤ shortCost n C C := by unfold shortCost; positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (length_increase hf hb τ) (Nat.cast_nonneg _)) hq

end Subthree.Labels
