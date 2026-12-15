import Subthree.SpectralThreshold

/-! Positive parts after thresholding have bounded trace and achieve the required pairing with the residual. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {c a η : ℝ}

lemma axes_pair (Q : Axes I) (e d : I → ℝ) :
    ⟪Q.mat e,Q.mat d⟫ = ∑ i, e i * d i := by
  rw [inner_trace, Q.symm, ← Q.mul, Q.trace]

lemma axes_positive (Q : Axes I) {d : I → ℝ} (h : ∀ i, 0 ≤ d i) :
    (Q.mat d).PosSemidef := by
  have ht : (Matrix.diagonal d).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr h
  simpa only [Axes.mat,Matrix.conjTranspose_eq_transpose_of_trivial] using
    ht.mul_mul_conjTranspose_same Q.Q

lemma axes_bound (Q : Axes I) {d : I → ℝ} (h : ∀ i, 0 ≤ d i) :
    ‖Q.mat d‖ ≤ ∑ i, d i := by
  apply le_of_sq_le_sq _ (sum_nonneg fun _ _ => h _)
  rw [Q.norm_sq,pow_two,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := d) (fun j _ => h j) hi) (h i)

lemma clip_inner (Q : Axes I) (d : I → ℝ) (a : ℝ)
    (h : a * ∑ i, clip d a i = a*c) :
    ⟪Q.mat d - Q.mat (clip d a),Q.mat (clip d a)⟫ = a*c := by
  rw [← Q.sub,axes_pair,← h,mul_sum]
  exact sum_congr rfl fun i _ => clip_product d a i

end Normal
end Subthree.Ent
