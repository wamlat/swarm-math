import Subthree.CornerControl

/-! A rounded table at a single frequency. A complex multiplier
allows rotation on one side and the weights on the other side. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Tables

structure Tile where
  value : Bool → Bool → ℂ
  mag : ℝ
  err : ℝ

def Tile.eval (T : Tile) (r t : ℝ) :=
  chord r (chord t (T.value false false) (T.value false true))
    (chord t (T.value true false) (T.value true true))

def Accurate (T : Tile) (X : Cell) (z F : ℂ) : Prop :=
  ∃ M : ℝ, X.Encloses z M ∧ ‖F‖*M ≤ T.mag ∧
    ∀ i j, ‖T.value i j‖ ≤ T.mag ∧
      ‖F*Complex.exp ((X.vertex i j).cgf z) - T.value i j‖ + ‖F‖*(M*X.factor z) ≤ T.err

variable {r t : ℝ} {X : Cell} {z F : ℂ} {T : Tile}

lemma norm_blend (ht : t ∈ Icc (0:ℝ) 1) {a b : ℂ} {M : ℝ}
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) : ‖chord t a b‖ ≤ M :=
  (chord_norm ht a b).trans (blend_le ht ha hb)

lemma err_blend (ht : t ∈ Icc (0:ℝ) 1) {a b c d : ℂ} {M : ℝ}
    (ha : ‖F*a-c‖ ≤ M) (hb : ‖F*b-d‖ ≤ M) :
    ‖F*chord t a b - chord t c d‖ ≤ M := by
  rw [show F*chord t a b = chord t (F*a) (F*b) by unfold chord; ring]
  exact (chord_error ht ha hb).trans_eq (blend_const t M)

namespace Accurate

lemma mag (h : Accurate T X z F) (hz : z.re ∈ Ico (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖F*X.phi z r t‖ ≤ T.mag := by
  obtain ⟨M,he,hh,_⟩ := h
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (he.bound hz hr ht) (norm_nonneg _)).trans hh

lemma interp (h : Accurate T X z F)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : ‖T.eval r t‖ ≤ T.mag := by
  obtain ⟨_,_,_,hh⟩ := h
  exact norm_blend hr (norm_blend ht (hh false false).1 (hh false true).1)
    (norm_blend ht (hh true false).1 (hh true true).1)

theorem error (h : Accurate T X z F) (hz : z.re ∈ Ico (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖F*X.phi z r t - T.eval r t‖ ≤ T.err := by
  obtain ⟨M,he,_,hh⟩ := h
  have hu (i j) := le_sub_iff_add_le.mpr (hh i j).2
  have hv : ‖F*X.corners z r t - T.eval r t‖ ≤ T.err - ‖F‖*(M*X.factor z) :=
    err_blend hr (err_blend ht (hu false false) (hu false true))
      (err_blend ht (hu true false) (hu true true))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F*X.corners z r t) _).trans
  rw [← mul_sub,norm_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (he.error hz hr ht) (norm_nonneg _))
    hv).trans_eq (by ring)

end Accurate

end Tables

end Cells

end Sampling

end Subthree.Marginal.Extreme
