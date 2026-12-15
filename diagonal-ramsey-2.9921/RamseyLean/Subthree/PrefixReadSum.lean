import Subthree.PrefixReader

/-! Summing differences of values by their ordinal is the same as summing once over the leaders. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {q j l d : ℕ}

def gap (d t : ℕ) (f g : ℕ → ℝ) :=
  (t:ℝ)^d * ∑ l ∈ range t, |f l - g l|

lemma gap_nn (d t : ℕ) (f g : ℕ → ℝ) : 0 ≤ gap d t f g :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)

lemma gap_at {t : ℕ} (hl : l < t) (f g : ℕ → ℝ) :
    |f l - g l| ≤ gap 0 t f g := by
  rw [gap,pow_zero,one_mul]
  exact single_le_sum (f := fun j => |f j - g j|) (fun j _ => abs_nonneg _) (mem_range.mpr hl)

def rowGap (B : Input μ n) (q d : ℕ) (f g : Field B q) (i : ℕ) (w : Pair W i) :=
  gap d (snapshot B q i w).size (fun l => readAt B q f l i w) (fun l => readAt B q g l i w)

lemma rowGap_eq (B : Input μ n) (q d : ℕ) (f g : Field B q) (i : ℕ) (w : Pair W i) :
    rowGap B q d f g i w = ((roots B q i w).card:ℝ)^d *
      ∑ l ∈ roots B q i w, |f i l w.1 w.2 - g i l w.1 w.2| := by
  rw [rowGap,gap,sum_range,← sum_coe_sort (roots B q i w)]
  apply congrArg (_ * ·)
  refine ((enumerate B q i w).sum_comp (fun l =>
    |readAt B q f l.val i w - readAt B q g l.val i w|)).symm.trans ?_
  apply sum_congr rfl
  intro l _
  exact congrArg abs (congrArg₂ (· - ·) (read_before l.property f) (read_before l.property g))

end Subthree.Frob.Prefix
