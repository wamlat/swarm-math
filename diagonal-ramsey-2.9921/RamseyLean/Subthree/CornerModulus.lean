import Subthree.EndpointHeight

/-! For high frequencies only the four vertex moduli at this
frequency are needed. At lower frequencies the zero-frequency
vertices give a common bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

def refPoint (z : ℂ) : ℂ := if z.re^2 ≤ 3*z.im^2 then z else (z.re:ℂ)

lemma ref_edge (s : Span) {z : ℂ} {t : ℝ} (hz : z.re ∈ Ico (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ j : Bool, (H z (blend t s.c s.d)).re ≤ (H (refPoint z) (blend (edge j) s.c s.d)).re := by
  have hu := blend_mem ht s.le
  unfold refPoint
  split_ifs with h
  · have he := Shape.endpoint s hz h hu
    rcases le_total (H z s.c).re (H z s.d).re with hv|hv
    · exact ⟨true,by rw [show edge true = 1 by rfl,blend_finish]; rwa [max_eq_right hv] at he⟩
    exact ⟨false,by rw [show edge false = 0 by rfl,blend_start]; rwa [max_eq_left hv] at he⟩
  refine ⟨true,?_⟩
  rw [show edge true = 1 by rfl,blend_finish]
  exact (H_vertical (w := (z.re:ℂ)) hz (s.subset hu) rfl (by simp [sq_nonneg])).trans
    (H_scale hz (s.subset hu).1 s.high hu.2)

lemma zero_ref (z : ℂ) : (H z 0).re ≤ (H (refPoint z) 0).re := by
  unfold refPoint
  split
  · exact le_rfl
  rw [H_re_zero,H_re_zero,Complex.ofReal_im,Complex.ofReal_re]
  linarith only [sq_nonneg z.im]

namespace Cell
variable (X : Cell) {r t : ℝ} {z : ℂ} {M : ℝ}

def Encloses (z : ℂ) (M : ℝ) : Prop :=
  ∀ i j, ‖Complex.exp ((X.vertex i j).cgf (refPoint z))‖ ≤ M

lemma ref_exp (hz : z.re ∈ Ico (0:ℝ) 1) (h : X.Encloses z M) (hr : r ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : exp ((X.point r t).cgf z).re ≤ M := by
  obtain ⟨j,hj⟩ := ref_edge X.scale hz ht
  have he : exp ((X.point r (edge j)).cgf (refPoint z)).re ≤ M := by
    have hl := h false j
    have hu := h true j
    rw [Complex.norm_exp] at hl hu
    rw [X.affine (refPoint z) r]
    exact chord_exp hr hl hu
  apply le_trans _ he
  rw [Real.exp_le_exp,Data.cgf_re,Data.cgf_re]
  exact add_le_add (mul_le_mul_of_nonneg_left (zero_ref z) (le_blend hr X.ha X.ha'))
    (mul_le_mul_of_nonneg_left hj (X.b_mem hr t).1)

end Cell

end Cells

end Sampling

end Subthree.Marginal.Extreme
