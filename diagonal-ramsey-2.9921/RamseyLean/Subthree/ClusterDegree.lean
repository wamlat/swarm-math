import Subthree.ClusterLinks

/-! Including the diagonal, every position has at most twice the scale parameter many forbidden partners. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

def hood (M : L → L → ℝ) (δ : ℝ) (l : L) := univ.filter (link M δ l)

lemma hood_mem (M : L → L → ℝ) (δ : ℝ) (l q : L) :
    q ∈ hood M δ l ↔ link M δ l q := by simp [hood]

lemma Family.hood_bound [DecidableEq L] (hf : Family μ u n k C) (hg : Family μ v n m D)
    (hc : cutoff C C n ≤ pairLevel n) (hd : cutoff D D n ≤ pairLevel n) (l : L) :
    (hood (peak μ u v n) (pairLevel n) l).card ≤ 2*n := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  let S := high (joint μ n u u l) (pairLevel n)
  let T := high (joint μ n v v l) (pairLevel n)
  have h₁ : S.card < n := hf.degree hf l ((cost_lt hf.constant hf.constant hf.power).trans_le
    (mul_le_mul_of_nonneg_left hc hn))
  have h₂ : T.card < n := hg.degree hg l ((cost_lt hg.constant hg.constant hg.power).trans_le
    (mul_le_mul_of_nonneg_left hd hn))
  have he : hood (peak μ u v n) (pairLevel n) l ⊆ insert l (S ∪ T) := by
    intro q hq
    simp only [hood_mem,link,peak,le_max_iff] at hq
    simpa only [mem_insert,mem_union,S,T,high,mem_filter,mem_univ,true_and,eq_comm] using hq
  apply (card_le_card he).trans
  have h₃ := card_union_le S T
  have h₄ := card_insert_le l (S ∪ T)
  omega

end Subthree.Labels
