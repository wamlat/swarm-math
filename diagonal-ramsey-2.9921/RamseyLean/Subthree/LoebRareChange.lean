import Subthree.RunBatchTransfer

/-! Replacing a statistic off the successful event changes the restricted mean by at most the mean of the error bound on the exceptional set. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}

variable [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)} {f g : ∀ i, W i → ℝ}

lemma masked_change {Z : ∀ i, W i → ℝ} (E F : Event W) {i : ℕ}
    (hf : ∀ w, |f i w| ≤ Z i w) (hg : ∀ w, |g i w| ≤ Z i w)
    (he : ∀ w, w ∉ F i → f i w = g i w) :
    |(μ i).mean (masked E f i) - (μ i).mean (masked E g i)| ≤
      (μ i).mean (fun w => mark F i w * (Z i w + Z i w)) := by
  rw [← Weights.mean_sub]
  apply (Residual.Pivot.mean_abs _ _).trans
  apply Weights.mean_mono
  intro w
  by_cases hb : w ∈ F i
  · have hz := (abs_nonneg _).trans (hf w)
    by_cases ha : w ∈ E i
    · simpa only [masked,mark,ite_eq_left ha,ite_eq_left hb,one_mul] using
        (abs_sub (f i w) (g i w)).trans (add_le_add (hf w) (hg w))
    simp [masked,mark,ha,hb,add_nonneg hz hz]
  simp [masked,mark,hb,he w hb]

end Subthree.Frob.Loeb
