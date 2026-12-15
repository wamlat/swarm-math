import Subthree.MeshLists

/-! Uniform mean square error after rounding an entire list. -/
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
open Ultra
variable (hf : Family μ f n k C)
include hf

lemma rounded_error (m : ℕ) :
    ‖rows μ (fun w l => rounded m (f w l)) - rows μ f‖ ≤
      √(allowance m) * (√(k:ℝ) * √(n:ℝ)) := by
  have he : rows μ (fun w l => rounded m (f w l)) - rows μ f =
      rows μ (fun w l => rounded m (f w l)-f w l) := by
    ext w l
    simp only [rows,Matrix.of_apply,Matrix.sub_apply,mul_sub]
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,row_length,mul_pow,mul_pow,Real.sq_sqrt (allowance_pos m).le,
    Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),← Nat.cast_mul]
  apply μ.mean_le
  intro w
  apply le_trans _ (mul_le_mul_of_nonneg_left (hf.length w) (allowance_pos m).le)
  rw [mul_sum]
  exact sum_le_sum fun i _ => (rounded_estimate m (hf.nonneg w i) (hf.one w i)).2.2

end Padded
end Subthree.Frob
