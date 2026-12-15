import Subthree.ClusterMissing

/-! A direct sum of the two shell energies controls the expected number of missed edges. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

lemma edge_loss (hf : Family μ u n k C) (hg : Family μ v n m D) (r : ℕ) (l q : L) :
    (Wick.squared μ).mean (fun w => pairLoss u v (lost (peak μ u v n) n r) w l q) ≤
      (shell (pairLevel n) (radius r) (joint μ n u u l q) +
        shell (pairLevel n) (radius r) (joint μ n v v l q)) / (n:ℝ)^2 := by
  by_cases h : lost (peak μ u v n) n r l q
  · rw [pair_mean hf.power μ u v h]
    exact div_le_div_of_nonneg_right
      (shell_max (hf.joint_bound hf l q).1 (hg.joint_bound hg l q).1 h.1 h.2.le) (sq_nonneg _)
  rw [pair_off μ u v h]
  exact div_nonneg (add_nonneg (shell_pos _ _ _) (shell_pos _ _ _)) (sq_nonneg _)

lemma edge_mean [DecidableEq L] (hf : Family μ u n k C) (hg : Family μ v n m D)
    (hc : cutoff C C n ≤ pairLevel n) (hd : cutoff D D n ≤ pairLevel n)
    (hl : pairLevel n ≤ radius r) :
    (Wick.squared μ).mean (edgeFee (peak μ u v n) u v n r) ≤
      thinEnergy k C (radius r) + thinEnergy m D (radius r) := by
  unfold edgeFee
  simp only [mean_fin]
  apply le_trans _ (add_le_add (hf.thin hc hl) (hg.thin hd hl))
  simp only [← add_div,medium,← sum_add_distrib,sum_div]
  exact sum_le_sum fun l _ => sum_le_sum fun q _ => edge_loss hf hg r l q

end Subthree.Labels
