import Subthree.ClusterPath

/-! An unlinked pair has expected match weight at most the square of the pair frequency barrier. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

lemma path_loss (hf : Family μ u n k C) (hg : Family μ v n m D) (l q : L) :
    (Wick.squared μ).mean (fun w => pairLoss u v (freePair (peak μ u v n) n) w l q) ≤
      pairLevel n ^ 2 / (n:ℝ)^2 := by
  by_cases h : freePair (peak μ u v n) n l q
  · rw [pair_mean hf.power μ u v h]
    have hb : peak μ u v n l q ≤ pairLevel n := (lt_of_not_ge (fun he => h (Or.inr he))).le
    have ha := (le_max_left _ _).trans hb
    have hc := (le_max_right _ _).trans hb
    rw [sq (pairLevel n)]
    exact div_le_div_of_nonneg_right (mul_le_mul ha hc (hg.joint_bound hg _ _).1
      ((hf.joint_bound hf _ _).1.trans ha)) (sq_nonneg _)
  rw [pair_off μ u v h]
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

lemma path_row (hf : Family μ u n k C) (hg : Family μ v n m D) (r : ℕ)
    {S : Finset L} (h : S.card ≤ zoneSize r) :
    ∑ l ∈ S, ∑ q ∈ S, (Wick.squared μ).mean
        (fun w => pairLoss u v (freePair (peak μ u v n) n) w l q) ≤
      (zoneSize r:ℝ)^2 * (pairLevel n ^ 2 / (n:ℝ)^2) := by
  apply (sum_le_sum fun l _ => sum_le_sum fun q _ => path_loss hf hg l q).trans
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) _) (by positivity)

end Subthree.Labels
