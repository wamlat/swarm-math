import Subthree.MassDirection

/-! The variation in the scale direction has two sources, a
first difference squared and a second divided difference. -/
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

lemma endpoints (hz : z.re ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    ‖(X.point r 1).cgf z - (X.point r 0).cgf z‖ ≤
      X.m*((X.scale.d-X.scale.c)*X.scale.B1 z) := by
  have hb := X.b_mem hr 0
  have he := X.scale.change hz (right_mem_Icc.mpr X.scale.le) (left_mem_Icc.mpr X.scale.le)
  rw [abs_of_nonneg (sub_nonneg.mpr X.scale.le)] at he
  simp only [point] at hb
  simp only [Data.cgf,point,blend_start,blend_finish,add_sub_add_left_eq_sub]
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hb.1]
  exact mul_le_mul hb.2 he (norm_nonneg _) X.m_nn

lemma difference (hz : z.re ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(X.point r t).cgf z - chord t ((X.point r 0).cgf z) ((X.point r 1).cgf z)‖ ≤
      X.m*((X.scale.d-X.scale.c)^2 * X.scale.B2 z / 4) := by
  have hb := X.b_mem hr t
  have he : (X.point r t).cgf z - chord t ((X.point r 0).cgf z) ((X.point r 1).cgf z) =
      ((X.point r t).b:ℂ)*(H z (blend t X.scale.c X.scale.d) -
        chord t (H z X.scale.c) (H z X.scale.d)) := by
    simp only [Data.cgf,point,blend_start,blend_finish,chord]
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hb.1]
  exact mul_le_mul hb.2 (X.scale.interpolate hz ht) (norm_nonneg _) X.m_nn

def scaleCost (z : ℂ) :=
  (X.scale.d-X.scale.c)^2 * (2*X.m*X.scale.B2 z + (X.m * X.scale.B1 z)^2) / 8

lemma scale_error (hz : z.re ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖X.phi z r t - chord t (X.phi z r 0) (X.phi z r 1)‖ ≤ X.M z * X.scaleCost z := by
  apply (interp_exp ht (X.M_ok hz hr start) (X.M_ok hz hr finish) (X.M_ok hz hr ht)
    (X.endpoints hz hr) (X.difference hz hr ht)).trans_eq
  unfold scaleCost
  ring

end Cell

end Cells

end Sampling

end Subthree.Marginal.Extreme
