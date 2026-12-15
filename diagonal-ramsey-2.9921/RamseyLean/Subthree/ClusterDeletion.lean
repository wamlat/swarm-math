import Subthree.ClusterProbabilities

/-! Charge every deleted match to its row energy. The total expected charge vanishes as the stage grows. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

def dropFee (M : L → L → ℝ) (u v : W → L → ℝ) (r : ℕ) (w : W × W) :=
  ∑ l, (radius r * rowEnergy M l) * score u v w l

lemma rowEnergy_nn (M : L → L → ℝ) (l : L) : 0 ≤ rowEnergy M l :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma drop_nn (hf : Family μ u n k C) (hg : Family μ v n m D) (M : L → L → ℝ) (r : ℕ)
    (w : W × W) : 0 ≤ dropFee M u v r w :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (radius_pos _).le (rowEnergy_nn _ _))
    (score_nn hf hg _ _)

lemma stays_of_small (hf : Family μ u n k C) (hg : Family μ v n m D) {w : W × W}
    {l : L} (hl : l ∈ matchSet u v w) (hs : dropFee M u v r w < 1) :
    stays M r l := by
  have ht := (single_le_sum (f := fun q => (radius r * rowEnergy M q) * score u v w q)
    (fun _ _ => mul_nonneg (mul_nonneg (radius_pos _).le (rowEnergy_nn _ _))
      (score_nn hf hg _ _)) (mem_univ l)).trans_lt hs
  rw [(mem_matchSet ..).mp hl,mul_one,radius,inv_mul_lt_iff₀ (by positivity),mul_one] at ht
  exact ht.le

lemma drop_mean [DecidableEq L] (hf : Family μ u n k C) (hg : Family μ v n m D) (r : ℕ) :
    (Wick.squared μ).mean (dropFee (peak μ u v n) u v r) ≤
      radius r * (massBound k C + massBound m D) * (C*D) := by
  unfold dropFee
  simp only [mean_fin,Weights.mean_scale]
  have hc := hf.constant
  have hd := hg.constant
  have hn := hf.power
  refine (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (score_mean hf hg l)
    (mul_nonneg (radius_pos r).le (rowEnergy_nn (peak μ u v n) l))).trans ?_
  rw [← sum_mul,← mul_sum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (peak_energy hf hg)
    (radius_pos r).le) (by positivity)).trans ?_
  apply le_of_eq
  field_simp

end Subthree.Labels
