import Subthree.ListMixer

/-! The two coefficients in the decomposition are uniform along
the entire sequence. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable {A B : Matrix I J ℝ} {D : Matrix J K ℝ} {d e : ℕ}

omit [Fintype I] [Fintype J] in
lemma Thin.neg (h : Thin A d) : Thin (-A) d :=
  h.of_relation fun i j hi => by rw [Matrix.neg_apply,hi,neg_zero]

omit [Fintype I] [Fintype J] in
lemma up_difference (A : Matrix I J ℝ) : up A - up (-A) = A := by
  ext i j
  simp only [up,Matrix.sub_apply,Matrix.of_apply,Matrix.neg_apply]
  rcases le_total (A i j) 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

theorem split_mixer {c : ℝ} (hc : 0 ≤ c) (hr : Thin A d) (ht : Thin Aᵀ d) (ha : Op A c) :
    ∃ B D : Matrix I J ℝ, Mixer B d ∧ Mixer D d ∧ A = scale d c • (B-D) := by
  have hb := up_mixer hc hr ht fun i j => (le_abs_self _).trans (Op.entry ha i j)
  have hv : Thin (-A)ᵀ d := by rw [Matrix.transpose_neg]; exact ht.neg
  have hg := up_mixer hc hr.neg hv fun i j => by
    rw [Matrix.neg_apply]
    exact (neg_le_abs _).trans (Op.entry ha i j)
  refine ⟨_,_,hb,hg,?_⟩
  rw [← smul_sub,up_difference,smul_inv_smul₀ (scale_pos hc d).ne']

end Padded
end Subthree.Frob
