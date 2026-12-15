import Subthree.ClusterDeletion

/-! The fee for missing edges forces every surviving linked pair to lie in one another’s stage neighbourhoods. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

def lost (M : L → L → ℝ) (n r : ℕ) (l q : L) :=
  pairLevel n ≤ M l q ∧ M l q < radius r

def edgeFee (M : L → L → ℝ) (u v : W → L → ℝ) (n r : ℕ) (w : W × W) :=
  ∑ l, ∑ q, pairLoss u v (lost M n r) w l q

lemma edge_nn (hf : Family μ u n k C) (hg : Family μ v n m D) (M : L → L → ℝ) (r : ℕ)
    (w : W × W) : 0 ≤ edgeFee M u v n r w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => pair_nn hf hg _ _ _ _

lemma link_of_small (hf : Family μ u n k C) (hg : Family μ v n m D)
    {w : W × W} {l q : L} (hl : l ∈ matchSet u v w) (hq : q ∈ matchSet u v w)
    (hs : edgeFee M u v n r w < 1) (he : link M (pairLevel n) l q) :
    link M (radius r) l q := by
  rcases he with he|he
  · exact Or.inl he
  refine Or.inr (le_of_not_gt fun ht => ?_)
  have hb := single_le_sum (f := fun a => ∑ b, pairLoss u v (lost M n r) w a b)
    (fun _ _ => sum_nonneg fun _ _ => pair_nn hf hg _ _ _ _) (mem_univ l)
  have ha := single_le_sum (f := pairLoss u v (lost M n r) w l)
    (fun _ _ => pair_nn hf hg _ _ _ _) (mem_univ q)
  have hc := (ha.trans hb).trans_lt hs
  rw [pair_one hl hq ⟨he,ht⟩] at hc
  exact (lt_irrefl _ hc)

end Subthree.Labels
