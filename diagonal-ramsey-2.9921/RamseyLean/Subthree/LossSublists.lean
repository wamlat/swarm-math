import Subthree.LossSharp

/-! The same deleted sets control every pair of fractional sublists. Split the difference into two nonnegative rectangles per position. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  [DecidableEq V] {a : I → Finset V} {b r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {η c : ℝ}

def subCost (n k m : ℕ) (b B C D δ : ℝ) :=
  |sharpCost n k m b B C D δ| + 2 * signCost n k m b B C D

omit [DecidableEq V] in
lemma hit_partition (μ : Weights W) (f g u v : W → I → ℝ) (H : I → W → W → ℝ) :
    onHits μ f g H =
      onHits μ u v H + onHits μ (f-u) g H + onHits μ u (g-v) H := by
  simp only [onHits,← Weights.mean_add,← sum_add_distrib]
  congr 1
  funext w
  apply sum_congr rfl
  intro l _
  simp only [Pi.sub_apply]
  ring

lemma TransferTest.sub_hits (h : TransferTest μ ν L b B)
    (hf : Family μ f n k C) (hg : Family μ g n m D)
    (hr : n/r ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hu : ∀ i l, 0 ≤ u i l ∧ u i l ≤ f i l)
    (hv : ∀ i l, 0 ≤ v i l ∧ v i l ≤ g i l) :
    |onHits μ u v (remainingScore ν L r (highColumns μ L g δ))| ≤
      subCost n k m b B C D δ := by
  let a := highColumns μ L g δ
  have hu' := Padded.dominated hf hu
  have hv' := Padded.dominated hg hv
  have hu'' : Family μ (f-u) n k C := Padded.dominated hf fun i l =>
    ⟨sub_nonneg.mpr (hu i l).2,sub_le_self _ (hu i l).1⟩
  have hv'' : Family μ (g-v) n m D := Padded.dominated hg fun i l =>
    ⟨sub_nonneg.mpr (hv i l).2,sub_le_self _ (hv i l).1⟩
  have ht := h.retain_upper hf hg hr hδ hd
  rw [hit_partition μ f g u v] at ht
  unfold subCost
  apply abs_le.mpr
  constructor
  · linarith only [h.retain_lower hu' hv' hr a,signCost_nn n k m b B C D,
      abs_nonneg (sharpCost n k m b B C D δ)]
  linarith only [ht,h.retain_lower hu'' hg hr a,h.retain_lower hu' hv'' hr a]

end Subthree.Labels
