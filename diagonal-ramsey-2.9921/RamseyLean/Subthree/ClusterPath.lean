import Subthree.ClusterMissingBound

/-! Count pairs of matched endpoints that are unlinked despite sharing a centre at the fixed stage. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

def pathFee (M : L → L → ℝ) (u v : W → L → ℝ) (n r : ℕ) (w : W × W) :=
  ∑ a, ∑ l ∈ zone M r a, ∑ q ∈ zone M r a, pairLoss u v (freePair M n) w l q

lemma path_nn (hf : Family μ u n k C) (hg : Family μ v n m D) (M : L → L → ℝ) (r : ℕ)
    (w : W × W) : 0 ≤ pathFee M u v n r w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => pair_nn hf hg _ _ _ _

lemma path_link (hf : Family μ u n k C) (hg : Family μ v n m D)
    {w : W × W} {a l q : L} (hl : l ∈ matchSet u v w) (hq : q ∈ matchSet u v w)
    (hs : pathFee M u v n r w < 1) (h₁ : l ∈ zone M r a) (h₂ : q ∈ zone M r a) :
    link M (pairLevel n) l q := by
  by_contra ht
  let f := pairLoss u v (freePair M n) w
  have hb := single_le_sum (f := fun x => ∑ y ∈ zone M r x, ∑ z ∈ zone M r x, f y z)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => pair_nn hf hg _ _ _ _) (mem_univ a)
  have ha := single_le_sum (f := fun y => ∑ z ∈ zone M r a, f y z)
    (fun _ _ => sum_nonneg fun _ _ => pair_nn hf hg _ _ _ _) h₁
  have hc := single_le_sum (f := f l) (fun _ _ => pair_nn hf hg _ _ _ _) h₂
  have he : f l q = 1 := pair_one hl hq ht
  exact lt_irrefl _ (he.symm.le.trans_lt ((hc.trans (ha.trans hb)).trans_lt hs))

end Subthree.Labels
