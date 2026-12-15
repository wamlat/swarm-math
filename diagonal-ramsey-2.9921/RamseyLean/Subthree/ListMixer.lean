import Subthree.SlotDegree

/-! A nonnegative coefficient matrix with all row and column sums
at most one acts directly on fractional lists. Every bounded sparse
matrix splits as a scaled difference of two such matrices. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable {A B : Matrix I J ℝ} {D : Matrix J K ℝ} {d e : ℕ}

structure Mixer (A : Matrix I J ℝ) (d : ℕ) : Prop where
  rows : Thin A d
  cols : Thin Aᵀ d
  nn : ∀ i j, 0 ≤ A i j
  row : ∀ i, ∑ j, A i j ≤ 1
  col : ∀ j, ∑ i, A i j ≤ 1

def scale (d : ℕ) (c : ℝ) := ((d:ℝ)+1)*(c+1)
def up (A : Matrix I J ℝ) := Matrix.of fun i j => max (A i j) 0

variable {c : ℝ}

lemma scale_pos (hc : 0 ≤ c) (d : ℕ) : 0 < scale d c := by unfold scale; positivity

omit [Fintype I] in
lemma sum_bound (h : Thin A d) (hc : 0 ≤ c) (ha : ∀ i j, A i j ≤ c) (i : I) :
    (∑ j, A i j) ≤ scale d c := by
  obtain ⟨s,hs,he⟩ := h i
  rw [← sum_subset (subset_univ s) (fun j _ hj => he j hj)]
  apply (sum_le_card_nsmul s _ c (fun j _ => ha i j)).trans
  rw [nsmul_eq_mul,scale]
  exact mul_le_mul ((Nat.cast_le.mpr hs).trans (le_add_of_nonneg_right zero_le_one))
    (le_add_of_nonneg_right zero_le_one) hc (by positivity)

omit [Fintype I] [Fintype J] in
lemma up_thin (h : Thin A d) : Thin (up A) d :=
  h.of_relation fun i j hi => by simp [up,hi]

omit [Fintype I] [Fintype J] in
lemma up_transpose (A : Matrix I J ℝ) : (up A)ᵀ = up Aᵀ := rfl

lemma up_mixer (hc : 0 ≤ c) (hr : Thin A d) (ht : Thin Aᵀ d)
    (ha : ∀ i j, A i j ≤ c) : Mixer ((scale d c)⁻¹ • up A) d := by
  have hs := scale_pos hc d
  have hu := up_thin hr
  have hv : Thin (up A)ᵀ d := up_thin ht
  have he : ∀ i j, up A i j ≤ c := fun i j => max_le (ha i j) hc
  refine ⟨hu.scale _,by rw [Matrix.transpose_smul]; exact hv.scale _,?_,?_,?_⟩
  · intro i j
    exact mul_nonneg (inv_nonneg.mpr hs.le) (le_max_right _ _)
  · intro i
    simp only [Matrix.smul_apply,smul_eq_mul,← mul_sum]
    rw [inv_mul_le_iff₀ hs,mul_one]
    exact sum_bound hu hc he i
  intro j
  simp only [Matrix.smul_apply,smul_eq_mul,← mul_sum]
  rw [inv_mul_le_iff₀ hs,mul_one]
  exact sum_bound hv hc (fun j i => he i j) j

end Padded
end Subthree.Frob
