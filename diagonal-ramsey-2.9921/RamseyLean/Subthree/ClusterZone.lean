import Subthree.ClusterEnergy

/-! The stage neighbourhoods have bounded size, including the distinguished position itself. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

def zoneSize (r : ℕ) := (r+1)^3 + 1

lemma high_energy (M : L → L → ℝ) (r : ℕ) (l : L) :
    ((high (M l) (radius r)).card:ℝ) * radius r ^ 2 ≤ rowEnergy M l := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum fun q hq => pow_le_pow_left₀ (radius_pos r).le
    (show radius r ≤ M l q from (mem_filter.mp hq).2) 2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)

lemma stays.small {l : L} (h : stays M r l) : (high (M l) (radius r)).card ≤ (r+1)^3 := by
  have he := (high_energy M r l).trans h
  rw [radius,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    ← pow_succ' (↑(r+1):ℝ)] at he
  exact_mod_cast he

lemma zone_card (M : L → L → ℝ) (r : ℕ) (l : L) :
    (zone M r l).card ≤ zoneSize r := by
  unfold zone
  split
  · rename_i h
    have ht : hood M (radius r) l ⊆ insert l (high (M l) (radius r)) := by
      intro q hq
      rw [hood_mem,link] at hq
      simpa only [mem_insert,high,mem_filter,mem_univ,true_and,eq_comm] using hq
    exact (card_le_card ht).trans ((card_insert_le _ _).trans (Nat.succ_le_succ h.small))
  simp

lemma zone_mem (M : L → L → ℝ) (r : ℕ) (l q : L) :
    q ∈ zone M r l ↔ stays M r l ∧ link M (radius r) l q := by
  by_cases h : stays M r l <;> simp [zone,h,hood_mem]

end Subthree.Labels
