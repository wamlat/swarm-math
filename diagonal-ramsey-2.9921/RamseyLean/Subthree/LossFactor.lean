import Subthree.LossSigned

/-! The retained score has a small pairing with any product of two bounded signed row functions supported on the matched positions. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  [DecidableEq V] {a : I → Finset V} {b r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {η c : ℝ}

lemma TransferTest.signed_hits (h : TransferTest μ ν L b B)
    (hf : Family μ f n k C) (hg : Family μ g n m D)
    (hr : n/r ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hu : ∀ i l, |u i l| ≤ f i l) (hv : ∀ i l, |v i l| ≤ g i l) :
    |onHits μ u v (remainingScore ν L r (highColumns μ L g δ))| ≤
      4 * subCost n k m b B C D δ := by
  have hu' : ∀ i l, |(-u) i l| ≤ f i l := by simpa only [Pi.neg_apply,abs_neg]
  have hv' : ∀ i l, |(-v) i l| ≤ g i l := by simpa only [Pi.neg_apply,abs_neg]
  rw [row_parts u,row_parts v,hit_sub_left,hit_sub_right,hit_sub_right]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) (abs_sub _ _)).trans
  apply (add_le_add (add_le_add
    (h.sub_hits hf hg hr hδ hd (positive_row_le hu) (positive_row_le hv))
    (h.sub_hits hf hg hr hδ hd (positive_row_le hu) (positive_row_le hv')))
    (add_le_add (h.sub_hits hf hg hr hδ hd (positive_row_le hu') (positive_row_le hv))
      (h.sub_hits hf hg hr hδ hd (positive_row_le hu') (positive_row_le hv')))).trans_eq
  ring

end Subthree.Labels
