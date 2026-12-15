import Subthree.LoebAtomError

/-! Uniform bound for the higher order terms beyond a chosen rank using only the size at that rank and the variance budget. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}

variable {k : ℕ}

lemma AtomBound.domination (h : AtomBound V c) (hk : c k * |t| ≤ 1/2) (i : ℕ) :
    |higherAtom (c (i+k)) t| ≤ 2 * |t|^3 * c k * charge (c (i+k)) := by
  have ht := h.sorted (Nat.le_add_left k i)
  refine (higher_small (h.nonneg _) ((mul_le_mul_of_nonneg_right ht (abs_nonneg t)).trans hk)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by positivity)) (charge_nn _)

lemma AtomBound.higher_summable (h : AtomBound V c) (t : ℝ) :
    Summable (fun i => higherAtom (c i) t) := by
  have hl := h.small.mul_const |t|
  rw [zero_mul] at hl
  obtain ⟨k,hk⟩ := (hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  apply (summable_nat_add_iff k).mp
  have hs := (summable_nat_add_iff k).mpr h.energy
  exact Summable.of_norm_bounded (hs.mul_left (2 * |t|^3 * c k))
    (fun i => by rw [Real.norm_eq_abs]; exact h.domination hk.le i)

lemma AtomBound.higher_tail (h : AtomBound V c) (hk : c k * |t| ≤ 1/2) :
    |(∑' i, higherAtom (c i) t) - ∑ i ∈ range k, higherAtom (c i) t| ≤
      2 * |t|^3 * c k * V := by
  rw [← (h.higher_summable t).sum_add_tsum_nat_add k,add_sub_cancel_left,← Real.norm_eq_abs]
  have hs := (summable_nat_add_iff k).mpr h.energy
  have ha := (summable_nat_add_iff k).mpr (h.higher_summable t)
  have ht : (∑' i, charge (c (i+k))) ≤ V := by
    have hu := h.total
    rw [← h.energy.sum_add_tsum_nat_add k] at hu
    exact (le_add_of_nonneg_left (sum_nonneg fun i _ => charge_nn (c i))).trans hu
  refine (norm_tsum_le_tsum_norm ha.norm).trans ?_
  refine (ha.norm.tsum_le_tsum (fun i => ?_) (hs.mul_left (2 * |t|^3 * c k))).trans ?_
  · rw [Real.norm_eq_abs]
    exact h.domination hk i
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ht (mul_nonneg (by positivity) (h.nonneg k))

end Subthree.Frob.Loeb
