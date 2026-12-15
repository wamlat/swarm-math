import Subthree.ClusterDegree

/-! Bound the total number of excluded ordered pairs using the row degrees. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

lemma holes_eq (M : L → L → ℝ) (n : ℕ) :
    holes (freePair M n) = ∑ l, ((hood M (pairLevel n) l).card:ℝ) := by
  apply sum_congr rfl
  intro l _
  have he (q : L) : (if freePair M n l q then (0:ℝ) else 1) =
      (if link M (pairLevel n) l q then 1 else 0) := by
    by_cases h : link M (pairLevel n) l q <;> simp [freePair,h]
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one,hood]

lemma Family.holes_le [DecidableEq L] (hf : Family μ u n k C) (hg : Family μ v n m D)
    (hc : cutoff C C n ≤ pairLevel n) (hd : cutoff D D n ≤ pairLevel n) :
    holes (freePair (peak μ u v n) n) ≤ (k:ℝ)*2*n^3 := by
  rw [holes_eq]
  have hb (l : L) : ((hood (peak μ u v n) (pairLevel n) l).card:ℝ) ≤ ↑(2*n) :=
    Nat.cast_le.mpr (hf.hood_bound hg hc hd l)
  refine (sum_le_sum (s := univ) (fun l _ => hb l)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hf.size) (Nat.cast_nonneg _)).trans
  push_cast
  exact le_of_eq (by ring)

end Subthree.Labels
