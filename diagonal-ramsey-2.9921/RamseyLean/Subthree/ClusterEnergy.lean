import Subthree.ClusterRelation

/-! Cut off large row energies and use a fixed positive threshold on the remaining positions. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

def radius (r : ℕ) := ((↑(r+1):ℝ))⁻¹

lemma radius_pos (r : ℕ) : 0 < radius r := by unfold radius; positivity

lemma radius_le (r : ℕ) : radius r ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos r)

lemma radius_anti : Antitone radius :=
  fun _ _ h => inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.succ_le_succ h))

lemma radius_zero : Tendsto radius atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop

def rowEnergy (M : L → L → ℝ) (l : L) := ∑ q, M l q ^ 2

def stays (M : L → L → ℝ) (r : ℕ) (l : L) := rowEnergy M l ≤ ↑(r+1)

def zone (M : L → L → ℝ) (r : ℕ) (l : L) :=
  if stays M r l then hood M (radius r) l else ∅

lemma peak_energy [DecidableEq L] (hf : Family μ u n k C) (hg : Family μ v n m D) :
    ∑ l, rowEnergy (peak μ u v n) l ≤ (n:ℝ)^2 * (massBound k C + massBound m D) := by
  rw [mul_add]
  refine le_trans ?_ (add_le_add (Mixed.total hf) (Mixed.total hg))
  simp only [Mixed.sumSq,rowEnergy,← sum_add_distrib]
  refine sum_le_sum fun l _ => sum_le_sum fun q _ => ?_
  unfold peak
  rcases le_total (joint μ n u u l q) (joint μ n v v l q) with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)

end Subthree.Labels
