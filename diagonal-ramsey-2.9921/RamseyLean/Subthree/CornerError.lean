import Subthree.ScaleDirection

/-! Bilinear interpolation of the transform. The trivial bound
by twice the modulus is useful at the far end of the frequency grid. -/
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

def corners (z : ℂ) (r t : ℝ) :=
  chord r (chord t (X.phi z 0 0) (X.phi z 0 1)) (chord t (X.phi z 1 0) (X.phi z 1 1))

def error (z : ℂ) := X.M z * min 2 (X.massCost z + X.scaleCost z)

lemma corners_norm (hz : z.re ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : ‖X.corners z r t‖ ≤ X.M z := by
  have he {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
      ‖chord t (X.phi z u 0) (X.phi z u 1)‖ ≤ X.M z :=
    (chord_norm ht _ _).trans (blend_le ht (X.phi_bound hz hu start) (X.phi_bound hz hu finish))
  exact (chord_norm hr _ _).trans (blend_le hr (he start) (he finish))

theorem interpolate (hz : z.re ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖X.phi z r t - X.corners z r t‖ ≤ X.error z := by
  rw [error,mul_min_of_nonneg _ _ (X.M_pos z).le]
  apply le_min
  · rw [mul_two]
    exact (norm_sub_le _ _).trans (add_le_add
      (X.phi_bound hz hr ht) (X.corners_norm hz hr ht))
  have he := chord_error hr (X.scale_error hz start ht) (X.scale_error hz finish ht)
  rw [blend_const] at he
  rw [mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (X.mass_error hz hr ht) he)

lemma error_nn (hz : z.re ∈ Ico (0:ℝ) 1) : 0 ≤ X.error z :=
  (norm_nonneg _).trans (X.interpolate hz start start)

end Cell

end Cells

end Sampling

end Subthree.Marginal.Extreme
