import Subthree.LossClip

/-! Replace the first removed score in the pairing by a later one. Only the mean-square increment is charged. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}

lemma clip_shift {L v z t : ℝ} (h : |v| + 1 ≤ L) (ht : t ≤ 1) (w : ℝ) :
    t * |v-z| ≤ t^2 + (v-w)^2 + 2 * ((w-z) * (v-clipValue L z)) := by
  nlinarith only [clip_pair (z := z) h,clip_test (z := z) h ht,
    sq_nonneg ((v-w)-(v-clipValue L z))]

lemma onHits_mono (μ : Weights W) (hf : ∀ i l, 0 ≤ f i l) (hg : ∀ i l, 0 ≤ g i l)
    {X Y : I → W → W → ℝ} (h : ∀ l i j, X l i j ≤ Y l i j) :
    onHits μ f g X ≤ onHits μ f g Y :=
  (Wick.squared μ).mean_mono fun _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (h _ _ _) (mul_nonneg (hf _ _) (hg _ _))

def clipDiff (L : ℝ) (V Z : I → W → W → ℝ) (l : I) (i j : W) :=
  V l i j - clipValue L (Z l i j)

lemma onHits_shift (μ : Weights W) (hf : ∀ i l, 0 ≤ f i l) (hg : ∀ i l, 0 ≤ g i l)
    {X : I → W → W → ℝ} (Y Z : I → W → W → ℝ)
    {L t : ℝ} (h : ∀ l i j, |X l i j| + 1 ≤ L) (ht : t ≤ 1) :
    t * onHits μ f g (fun l i j => |X l i j - Z l i j|) ≤
      t^2 * onHits μ f g (fun _ _ _ => 1) +
      onHits μ f g (fun l i j => (X l i j - Y l i j)^2) +
      2 * onHits μ f g (fun l i j => (Y l i j - Z l i j) * clipDiff L X Z l i j) := by
  have he := onHits_mono μ hf hg (fun l i j =>
    clip_shift (z := Z l i j) (h l i j) ht (Y l i j))
  rw [onHits_scale,onHits_add,onHits_add,onHits_scale] at he
  simpa only [clipDiff,← onHits_scale,mul_one] using he

end Subthree.Labels
