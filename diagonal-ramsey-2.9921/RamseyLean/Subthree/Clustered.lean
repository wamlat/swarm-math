import Subthree.ClusterPathBound

/-! Success at a stage means every match is retained, all original links are detected, and linked components are cliques. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

structure Clustered (M : L → L → ℝ) (n r : ℕ) (T : Finset L) : Prop where
  kept : ∀ l ∈ T, stays M r l
  seen : ∀ l ∈ T, ∀ q ∈ T, link M (pairLevel n) l q → link M (radius r) l q
  clique : ∀ a ∈ T, ∀ l ∈ T, ∀ q ∈ T, link M (pairLevel n) a l →
    link M (pairLevel n) a q → link M (pairLevel n) l q

variable {T : Finset L}

lemma Clustered.mono (h : Clustered M n r T) (hs : r ≤ t) : Clustered M n t T := by
  refine ⟨fun l hl => (h.kept l hl).trans (Nat.cast_le.mpr (Nat.succ_le_succ hs)),?_,h.clique⟩
  intro l hl q hq he
  exact (h.seen l hl q hq he).imp_right fun hg => (radius_anti hs).trans hg

lemma Clustered.zone_iff (h : Clustered M n r T) (hr : pairLevel n ≤ radius r)
    {l q : L} (hl : l ∈ T) (hq : q ∈ T) :
    q ∈ zone M r l ↔ link M (pairLevel n) l q := by
  rw [zone_mem,and_iff_right (h.kept l hl)]
  exact ⟨fun he => he.imp_right fun hg => hr.trans hg,h.seen l hl q hq⟩

lemma clustered_of_small (hf : Family μ u n k C) (hg : Family μ v n m D) {w : W × W}
    (hd : dropFee M u v r w < 1) (he : edgeFee M u v n r w < 1)
    (hp : pathFee M u v n r w < 1) : Clustered M n r (matchSet u v w) := by
  have hk : ∀ l ∈ matchSet u v w, stays M r l := fun _ hl => stays_of_small hf hg hl hd
  refine ⟨hk,fun _ hl _ hq => link_of_small hf hg hl hq he,?_⟩
  intro a ha l hl q hq h₁ h₂
  exact path_link hf hg hl hq hp ((zone_mem ..).mpr
    ⟨hk a ha,link_of_small hf hg ha hl he h₁⟩) ((zone_mem ..).mpr
    ⟨hk a ha,link_of_small hf hg ha hq he h₂⟩)

end Subthree.Labels
