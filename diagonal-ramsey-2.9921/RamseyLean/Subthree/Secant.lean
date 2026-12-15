import Subthree.DiscreteBridge

/-! Convex interpolation on the real and complex lines. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

def blend (t a b : ℝ) := (1-t)*a+t*b
def chord (t : ℝ) (z w : ℂ) := ((1-t:ℝ):ℂ)*z+(t:ℂ)*w

variable {t a b A B : ℝ} {z w u v : ℂ}

lemma blend_mono (ht : t ∈ Icc (0:ℝ) 1) (ha : a ≤ A) (hb : b ≤ B) :
    blend t a b ≤ blend t A B :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)

lemma blend_const (t a : ℝ) : blend t a a = a := by unfold blend; ring

lemma blend_le (ht : t ∈ Icc (0:ℝ) 1) (ha : a ≤ A) (hb : b ≤ A) :
    blend t a b ≤ A := (blend_mono ht ha hb).trans_eq (blend_const t A)

lemma le_blend (ht : t ∈ Icc (0:ℝ) 1) (ha : A ≤ a) (hb : A ≤ b) :
    A ≤ blend t a b := (blend_const t A).symm.trans_le (blend_mono ht ha hb)

lemma blend_mem (ht : t ∈ Icc (0:ℝ) 1) (hab : a ≤ b) :
    blend t a b ∈ Icc a b := ⟨le_blend ht le_rfl hab,blend_le ht hab le_rfl⟩

lemma chord_re (t : ℝ) (z w : ℂ) : (chord t z w).re = blend t z.re w.re := by
  simp [chord,blend]

lemma chord_norm (ht : t ∈ Icc (0:ℝ) 1) (z w : ℂ) :
    ‖chord t z w‖ ≤ blend t ‖z‖ ‖w‖ := by
  unfold chord
  apply (norm_add_le _ _).trans_eq
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2),Real.norm_of_nonneg ht.1,blend]

lemma chord_error (ht : t ∈ Icc (0:ℝ) 1) (hz : ‖z-u‖ ≤ A) (hw : ‖w-v‖ ≤ B) :
    ‖chord t z w - chord t u v‖ ≤ blend t A B := by
  rw [show chord t z w - chord t u v = chord t (z-u) (w-v) by unfold chord; ring]
  exact (chord_norm ht _ _).trans (blend_mono ht hz hw)

lemma chord_sub (t : ℝ) (z w : ℂ) : chord t z w - z = (t:ℂ)*(w-z) := by
  unfold chord
  push_cast
  ring

lemma chord_quarter (t : ℝ) : t*(1-t) ≤ 1/4 := by nlinarith only [sq_nonneg (t-1/2)]

lemma chord_exp (ht : t ∈ Icc (0:ℝ) 1) (hz : exp z.re ≤ A) (hw : exp w.re ≤ A) :
    exp (chord t z w).re ≤ A := by
  rw [chord_re]
  exact (Real.exp_le_exp.mpr (blend_le ht (le_max_left _ _) (le_max_right _ _))).trans
    (by rcases le_total z.re w.re with h|h
        · rwa [max_eq_right h]
        rwa [max_eq_left h])


end Cells

end Sampling

end Subthree.Marginal.Extreme
