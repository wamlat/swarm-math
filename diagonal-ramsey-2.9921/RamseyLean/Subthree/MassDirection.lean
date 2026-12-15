import Subthree.FourierCell

/-! Interpolation in the two possible mass directions. In the
direction of constant variance, the Gaussian part cancels. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Cell
variable (X : Cell) {r t : ℝ} {z : ℂ}

lemma direction (hz : z.re ∈ Ico (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(X.point 1 t).cgf z - (X.point 0 t).cgf z‖ ≤ |X.b'-X.b| * X.C z := by
  let c := blend t X.scale.c X.scale.d
  have hc : c ∈ X.scale.region := blend_mem ht X.scale.le
  simp only [Data.cgf,point,blend_start,blend_finish,C]
  have hl := X.law
  split_ifs at hl ⊢
  · have he : X.a' = X.a + X.b - X.b' := by linarith only [hl]
    have hd : (X.a':ℂ)*H z 0+X.b'*H z c - (X.a*H z 0 + X.b*H z c) =
        ((X.b'-X.b:ℝ):ℂ)*(H z c-z^2/2) := by
      rw [he,H_zero]
      push_cast
      ring
    rw [hd,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (X.scale.contrast_ok hz hc) (abs_nonneg _)
  have hd : (X.a':ℂ)*H z 0+X.b'*H z c - (X.a*H z 0 + X.b*H z c) =
      ((X.b'-X.b:ℝ):ℂ)*H z c := by
    rw [hl]
    push_cast
    ring
  rw [hd,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (X.scale.B0_ok hz hc) (abs_nonneg _)

lemma affine (z : ℂ) (r t : ℝ) :
    (X.point r t).cgf z = chord r ((X.point 0 t).cgf z) ((X.point 1 t).cgf z) := by
  simp only [Data.cgf,point,chord,blend]
  push_cast
  ring

def massCost (z : ℂ) := (X.b'-X.b)^2 * X.C z^2 / 8

lemma mass_error (hz : z.re ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖X.phi z r t - chord r (X.phi z 0 t) (X.phi z 1 t)‖ ≤ X.M z * X.massCost z := by
  have he := interp_exp hr (X.M_ok hz start ht) (X.M_ok hz finish ht) (X.M_ok hz hr ht)
    (X.direction hz ht) (B := 0) (by rw [X.affine z r t,sub_self,norm_zero])
  simpa only [phi,mul_pow,sq_abs,add_zero,massCost] using he

end Cell

end Cells

end Sampling

end Subthree.Marginal.Extreme
