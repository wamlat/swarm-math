import Subthree.LossSingleCharge

/-! Bound a shared column frequency simultaneously for all permitted pairs by a sum with nonnegative coefficients. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}

def pairPaid (f g : W → I → ℝ) (G : I → I → Prop) (M : I → I → ℝ) (w : W × W) :=
  ∑ l, ∑ q, pairLoss f g G w l q * M l q

variable {M : I → I → ℝ}

lemma pairPaid_nn (hf : Family μ f n k C) (hg : Family μ g n m D)
    (hm : ∀ l q, 0 ≤ M l q) (G : I → I → Prop) (w : W × W) :
    0 ≤ pairPaid f g G M w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (pair_nn hf hg _ _ _ _) (hm _ _)

lemma pairPaid_le (hf : Family μ f n k C) (hg : Family μ g n m D)
    (hm : ∀ l q, 0 ≤ M l q) {l q : I} (hl : l ∈ matchSet f g w)
    (hq : q ∈ matchSet f g w) (hp : G l q) : M l q ≤ pairPaid f g G M w := by
  have hn i j := mul_nonneg (pair_nn hf hg G w i j) (hm i j)
  unfold pairPaid
  apply le_trans _ (single_le_sum (fun i _ => sum_nonneg fun j _ => hn i j) (mem_univ l))
  apply le_trans _ (single_le_sum (fun j _ => hn l j) (mem_univ q))
  rw [pair_one hl hq hp,one_mul]

lemma pairPaid_mean (μ : Weights W) (f g : W → I → ℝ) (G : I → I → Prop)
    (M : I → I → ℝ) :
    (Wick.squared μ).mean (pairPaid f g G M) =
      ∑ l, ∑ q, (Wick.squared μ).mean (fun w => pairLoss f g G w l q) * M l q := by
  unfold pairPaid
  simp only [mean_fin,Weights.mean_right]

end Subthree.Labels
