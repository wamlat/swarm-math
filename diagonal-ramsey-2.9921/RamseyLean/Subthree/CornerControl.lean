import Subthree.CornerModulus

/-! Reuse the derivative bounds with the vertex modulus certificate. -/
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

def factor (z : ℂ) := min 2 (X.massCost z + X.scaleCost z)

variable {X : Cell} {M : ℝ}

namespace Encloses

lemma pos (h : X.Encloses z M) : 0 < M :=
  (norm_pos_iff.mpr (Complex.exp_ne_zero _)).trans_le (h true true)

lemma bound (h : X.Encloses z M) (hz : z.re ∈ Ico (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : ‖X.phi z r t‖ ≤ M := by
  rw [phi,Complex.norm_exp]
  exact X.ref_exp hz h hr ht

lemma corner (h : X.Encloses z M) (hz : z.re ∈ Ico (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : ‖X.corners z r t‖ ≤ M := by
  have he {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
      ‖chord t (X.phi z u 0) (X.phi z u 1)‖ ≤ M :=
    (chord_norm ht _ _).trans (blend_le ht (h.bound hz hu start) (h.bound hz hu finish))
  exact (chord_norm hr _ _).trans (blend_le hr (he start) (he finish))

lemma mass (h : X.Encloses z M) (hz : z.re ∈ Ico (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖X.phi z r t - chord r (X.phi z 0 t) (X.phi z 1 t)‖ ≤ M * X.massCost z := by
  have he := interp_exp hr (X.ref_exp hz h start ht) (X.ref_exp hz h finish ht)
    (X.ref_exp hz h hr ht) (X.direction hz ht) (B := 0) (by rw [X.affine z r t,sub_self,norm_zero])
  simpa only [phi,mul_pow,sq_abs,add_zero,massCost] using he

lemma scale (h : X.Encloses z M) (hz : z.re ∈ Ico (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖X.phi z r t - chord t (X.phi z r 0) (X.phi z r 1)‖ ≤ M * X.scaleCost z := by
  apply (interp_exp ht (X.ref_exp hz h hr start) (X.ref_exp hz h hr finish)
    (X.ref_exp hz h hr ht) (X.endpoints hz hr) (X.difference hz hr ht)).trans_eq
  unfold scaleCost
  ring

theorem error (h : X.Encloses z M) (hz : z.re ∈ Ico (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖X.phi z r t - X.corners z r t‖ ≤ M*X.factor z := by
  rw [factor,mul_min_of_nonneg _ _ h.pos.le]
  apply le_min
  · rw [mul_two]
    exact (norm_sub_le _ _).trans (add_le_add (h.bound hz hr ht) (h.corner hz hr ht))
  have he := chord_error hr (h.scale hz start ht) (h.scale hz finish ht)
  rw [blend_const] at he
  rw [mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h.mass hz hr ht) he)

end Encloses

end Cell

end Cells

end Sampling

end Subthree.Marginal.Extreme
