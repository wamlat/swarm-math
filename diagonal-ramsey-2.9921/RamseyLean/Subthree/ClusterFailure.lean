import Subthree.Clustered

/-! Bound the probability of failure by the sum of the three expected charges. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

def stageError (k m : ℕ) (C D : ℝ) (r : ℕ) :=
  radius r * (massBound k C + massBound m D) * (C*D) +
    (thinEnergy k C (radius r) + thinEnergy m D (radius r))

lemma stageError_zero (k m : ℕ) (C D : ℝ) :
    Tendsto (stageError k m C D) atTop (𝓝 0) := by
  simpa only [zero_mul,add_zero] using!
    ((radius_zero.mul_const (massBound k C + massBound m D)).mul_const (C*D)).add
      (((energy_limit k C C).comp radius_zero).add ((energy_limit m D D).comp radius_zero))

lemma failure_le (hf : Family μ u n k C) (hg : Family μ v n m D) (M : L → L → ℝ) (r : ℕ)
    (w : W × W) :
    (if ¬Clustered M n r (matchSet u v w) then (1:ℝ) else 0) ≤
      dropFee M u v r w + edgeFee M u v n r w + pathFee M u v n r w := by
  have hd := drop_nn hf hg M r w
  have he := edge_nn hf hg M r w
  have hp := path_nn hf hg M r w
  split
  · rename_i h
    by_contra! hs
    exact h (clustered_of_small hf hg (by linarith) (by linarith) (by linarith))
  exact add_nonneg (add_nonneg hd he) hp

theorem failure_mean [DecidableEq L] (hf : Family μ u n k C) (hg : Family μ v n m D)
    (hc : cutoff C C n ≤ pairLevel n) (hd : cutoff D D n ≤ pairLevel n)
    (hl : pairLevel n ≤ radius r) :
    (Wick.squared μ).mean (fun w =>
      if ¬Clustered (peak μ u v n) n r (matchSet u v w) then (1:ℝ) else 0) ≤
      stageError k m C D r + (k:ℝ) * (zoneSize r:ℝ)^2 * pairLevel n ^ 2 := by
  apply ((Wick.squared μ).mean_mono (failure_le hf hg (peak μ u v n) r)).trans
  rw [Weights.mean_add,Weights.mean_add]
  exact add_le_add (add_le_add (drop_mean hf hg r) (edge_mean hf hg hc hd hl))
    (path_mean hf hg r)

end Subthree.Labels
