import Subthree.PrefixOrdinalMark

/-! The expected unweighted error over leaders is bounded by the same error summed over all matches. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {q j l d : ℕ}
variable [∀ i, Nonempty (W i)]
  {Ω : Type} [MeasurableSpace Ω] {Y : Point (Pair W) → Ω} {H : Ω → History}
  {V : Paths Ω} {f g : Field B q} {X Z : Point (Pair W) → ℕ → ℝ}

omit [∀ i, Nonempty (W i)] in
lemma rowGap_le (B : Input μ n) (q : ℕ) (f g : Field B q) (i : ℕ) :
    (draws μ i).mean (rowGap B q 0 f g i) ≤
      onHits (μ i) ((lists B q true).f i) ((lists B q false).f i)
        (fun l w v => |f i l w v - g i l w v|) := by
  rw [onHits_binary _ (binary B q true i) (binary B q false i)]
  apply Weights.mean_mono
  intro w
  rw [rowGap_eq,pow_zero,one_mul]
  exact sum_le_sum_of_subset_of_nonneg (fun a ha => ((root_iff a).mp ha).1)
    (fun _ _ _ => abs_nonneg _)

end Subthree.Frob.Prefix
