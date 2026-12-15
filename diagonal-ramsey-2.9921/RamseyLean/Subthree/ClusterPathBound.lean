import Subthree.ClusterPathLoss

/-! The total path error goes to zero at each fixed stage. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

lemma path_mean (hf : Family μ u n k C) (hg : Family μ v n m D) (r : ℕ) :
    (Wick.squared μ).mean (pathFee (peak μ u v n) u v n r) ≤
      (k:ℝ) * (zoneSize r:ℝ)^2 * pairLevel n ^ 2 := by
  unfold pathFee
  simp only [mean_fin]
  apply (sum_le_sum fun l _ => path_row hf hg r (zone_card (peak μ u v n) r l)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hf.size) (by positivity)).trans ?_
  have hn := hf.power
  push_cast
  apply le_of_eq
  field_simp

end Subthree.Labels
