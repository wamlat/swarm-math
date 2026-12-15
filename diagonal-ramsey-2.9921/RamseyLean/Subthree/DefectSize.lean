import Subthree.PowerSeries

/-! Split at the square root of the power. A fourth moment of the Gram kernel suffices to bound the whole series error. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

lemma split_fourth {σ u z : ℝ} (hs : 0 ≤ σ) (hz : |z| ≤ A^2) :
    σ^3 * (|u| * z^4) ≤ σ^4 * z^4 + A^8 * u^4 := by
  rw [← mul_assoc]
  rcases le_total |u| σ with hu|hu
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [pow_succ σ 3]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [mul_comm (A^8)]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [← Even.pow_abs (by decide : Even 4) u,pow_succ |u| 3]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hu _) (abs_nonneg _)
  rw [← Even.pow_abs (by decide : Even 4) z,show (8:ℕ) = 2*4 from rfl,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) hz _

lemma Fit.error (h : Fit μ x n A B) (ha : 0 ≤ A) {D H : ℝ}
    (hd : 0 ≤ D) (hr : 0 < r) (hs : r ≤ D*n)
    (ht : μ.avg (fun i v => (Weighted.gram ν R r i v)^4) ≤ H) :
    √n * (defect μ ν R x)^2 ≤ D * (B + A^8 * H) := by
  let X := Weighted.gram ν R r
  let T := fun i v => ⟪x i,x v⟫
  have hp := h.power
  have hu : (√n)^3 * μ.avg (fun i v => |X i v| * T i v ^ 4) ≤ B + A^8 * H := by
    rw [← Weights.avg_scale]
    have he (i v) : |T i v| ≤ A^2 := by
      rw [← Real.norm_eq_abs,pow_two]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (h.length _) (h.length _) (norm_nonneg _) ha)
    apply (μ.avg_mono fun i v => split_fourth (u := X i v) (Real.sqrt_nonneg n) (he i v)).trans
    rw [Weights.avg_add,Weights.avg_scale,Weights.avg_scale,
      show (√n)^4 = n^2 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt hp.le]]
    exact add_le_add h.fourth (mul_le_mul_of_nonneg_left ht (by positivity))
  have he (i v) : Weighted.comp ν R (Weighted.flip R) i v = r * X i v :=
    (mul_inv_cancel_left₀ hr.ne' _).symm
  rw [defect_square]
  simp_rw [he,abs_mul,abs_of_pos hr,mul_assoc,Weights.avg_scale]
  have hw : 0 ≤ μ.avg (fun i v => |X i v| * T i v^4) := by
    rw [Weights.avg_rows]
    exact μ.mean_nonneg fun _ => μ.mean_nonneg fun _ => by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hd)
  rw [show (√n)^3 = √n*n by rw [pow_succ,Real.sq_sqrt hp.le,mul_comm]]
  change √n * (r * _) ≤ _
  rw [← mul_assoc,← mul_assoc,mul_left_comm D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)) hw

end Quad
end Subthree.Frob
