import Subthree.LossSharedCharge

/-! Weight approximation errors by the actual matches. Their expected total only uses the one-label probability estimate. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}

def paid (f g : W → I → ℝ) (c : I → ℝ) (w : W × W) :=
  ∑ l, score f g w l * c l

lemma paid_nn (hf : Family μ f n k C) (hg : Family μ g n m D) {c : I → ℝ}
    (hc : ∀ l, 0 ≤ c l) (w : W × W) : 0 ≤ paid f g c w :=
  sum_nonneg fun _ _ => mul_nonneg (score_nn hf hg _ _) (hc _)

lemma paid_le (hf : Family μ f n k C) (hg : Family μ g n m D) {c : I → ℝ}
    (hc : ∀ l, 0 ≤ c l) {l : I} (hl : l ∈ matchSet f g w) : c l ≤ paid f g c w := by
  apply le_trans _ (single_le_sum (f := fun j => score f g w j * c j)
    (fun j _ => mul_nonneg (score_nn hf hg _ _) (hc j)) (mem_univ l))
  rw [(mem_matchSet ..).mp hl,one_mul]

lemma paid_mean (hf : Family μ f n k C) (hg : Family μ g n m D) {c : I → ℝ}
    (hc : ∀ l, 0 ≤ c l) :
    (Wick.squared μ).mean (paid f g c) ≤ C*D/(n:ℝ)^2 * ∑ l, c l := by
  unfold paid
  rw [mean_fin,mul_sum]
  exact sum_le_sum fun l _ => by
    rw [Weights.mean_right]
    exact mul_le_mul_of_nonneg_right (score_mean hf hg l) (hc l)

end Subthree.Labels
