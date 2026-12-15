import Subthree.PrefixWeightedDistance

/-! Integrate the weighted leader comparison in the finite graph. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {q j l d : ℕ}

lemma roots_sub (B : Input μ n) (q i : ℕ) (w : Pair W i) :
    roots B q i w ⊆ active B q i w := fun a ha => ((root_iff a).mp ha).1

lemma rowGap_average (B : Input μ n) (q d : ℕ) (f g : Field B q) (a : ℝ) (i : ℕ) :
    a * (draws μ i).mean (rowGap B q d f g i) ≤
      a^2 * (draws μ i).mean (fun w =>
        (lists B q true).matchKernel (lists B q false) i w.1 w.2 ^ (2*d+1)) +
      onHits (μ i) ((lists B q true).f i) ((lists B q false).f i)
        (fun l w v => (f i l w v - g i l w v)^2) := by
  rw [onHits_binary _ (binary B q true i) (binary B q false i)]
  unfold Loeb.draws
  rw [← Weights.mean_scale,← Weights.mean_scale,← Weights.mean_add]
  apply Weights.mean_mono
  intro w
  have h := weighted_distance _ _ (roots_sub B q i w)
    (fun l => f i l w.1 w.2 - g i l w.1 w.2) d a
  rw [rowGap_eq]
  unfold active at h
  rw [Lists.found_eq (binary B q true) (binary B q false)] at h
  exact h

end Subthree.Frob.Prefix
