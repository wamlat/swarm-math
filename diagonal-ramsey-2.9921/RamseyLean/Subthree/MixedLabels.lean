import Subthree.SplitMixer

/-! Act on the labels in a fractional list by a nonnegative
matrix with row and column sums at most one. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {n k m : ℕ} {C D : ℝ}

variable {A : Matrix I J ℝ} {d : ℕ} {f : W → I → ℝ}

def mix (f : W → I → ℝ) (A : Matrix I J ℝ) (w : W) (j : J) := ∑ i, f w i * A i j

omit [Fintype J] in
lemma mix_rows (μ : Weights W) (f : W → I → ℝ) (A : Matrix I J ℝ) :
    rows μ (mix f A) = rows μ f * A := by
  ext w j
  simp only [rows,mix,Matrix.of_apply,Matrix.mul_apply,mul_sum,mul_assoc]

namespace Mixer
variable (h : Mixer A d) (hf : Family μ f n k C)
include h hf

lemma nonneg (w : W) (j : J) : 0 ≤ mix f A w j :=
  sum_nonneg fun i _ => mul_nonneg (hf.nonneg w i) (h.nn i j)

lemma le_one (w : W) (j : J) : mix f A w j ≤ 1 :=
  (sum_le_sum fun i _ => mul_le_of_le_one_left (h.nn i j) (hf.one w i)).trans (h.col j)

lemma rare (j : J) : μ.mean (fun w => mix f A w j) ≤ C/n := by
  have hc := hf.constant
  unfold mix
  rw [mean_fin]
  simp_rw [Weights.mean_right]
  apply (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hf.rare i) (h.nn i j)).trans
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (h.col j)

lemma total (w : W) : ∑ j, mix f A w j ≤ ↑(k*n) := by
  unfold mix
  rw [sum_comm]
  apply le_trans _ (hf.length w)
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (hf.nonneg w i) (h.row i)

lemma partial_bound (S : Finset J) :
    ∃ T : Finset I, T.card ≤ S.card*d ∧
      ∀ w, partialSum (mix f A) S w ≤ partialSum f T w := by
  classical
  choose U hu he using h.cols
  refine ⟨S.biUnion U,card_biUnion_le_card_mul _ _ d (fun j _ => hu j),fun w => ?_⟩
  unfold partialSum mix
  rw [sum_comm,← sum_subset (subset_univ (S.biUnion U)) ?_]
  swap
  · intro i _ hi
    exact sum_eq_zero fun j hj => mul_eq_zero_of_right _ (he j i
      (fun h => hi (mem_biUnion.mpr ⟨j,hj,h⟩)))
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (hf.nonneg w i) ((sum_le_sum_of_subset_of_nonneg
    (subset_univ S) fun j _ _ => h.nn i j).trans (h.row i))

end Mixer
end Padded
end Subthree.Frob
