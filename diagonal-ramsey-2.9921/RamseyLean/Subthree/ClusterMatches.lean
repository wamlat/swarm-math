import Subthree.ClusterShell

/-! One and two position match weights. Both rows are sampled independently from the same law. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

def score (u v : W → L → ℝ) (w : W × W) (l : L) := u w.1 l * v w.2 l

def matchSet (u v : W → L → ℝ) (w : W × W) : Finset L :=
  univ.filter fun l => score u v w l = 1

def pairLoss (u v : W → L → ℝ) (P : L → L → Prop) (w : W × W) (l q : L) :=
  if P l q then score u v w l * score u v w q else 0

omit [Fintype W] in
lemma mem_matchSet (u v : W → L → ℝ) (w : W × W) (l : L) :
    l ∈ matchSet u v w ↔ score u v w l = 1 := by simp [matchSet]

lemma score_nn (hf : Family μ u n k C) (hg : Family μ v n m D) (w : W × W) (l : L) :
    0 ≤ score u v w l := mul_nonneg (hf.nonneg _ _) (hg.nonneg _ _)

lemma pair_nn (hf : Family μ u n k C) (hg : Family μ v n m D) (P : L → L → Prop)
    (w : W × W) (l q : L) : 0 ≤ pairLoss u v P w l q := by
  unfold pairLoss
  split
  · exact mul_nonneg (score_nn hf hg _ _) (score_nn hf hg _ _)
  exact le_rfl

omit [Fintype W] in
lemma pair_one {P : L → L → Prop} {w : W × W} {l q : L}
    (hl : l ∈ matchSet u v w) (hq : q ∈ matchSet u v w) (hp : P l q) :
    pairLoss u v P w l q = 1 := by
  rw [pairLoss,ite_eq_left hp,(mem_matchSet ..).mp hl,(mem_matchSet ..).mp hq,one_mul]

end Subthree.Labels
