import Subthree.ShiftNonzero

/-! Divided differences of the translated integral are obtained by
inserting divided differences of the exponential. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

open Turns


def withH (s : ℝ) (A : ℝ → ℂ) (c : ℝ) := (∫ u, A u * H (line s u) c).re

namespace Signal
variable {s : ℝ} {A : ℝ → ℂ} (h : Signal s A)
include h

lemma behavior (ha : A 0 ≠ 0) (hr : ∀ u, A (-u) = (starRingEnd ℂ) (A u))
    (hs : SignOrder h.curve.j Set.univ) : h.curve.Behavior := by
  refine ⟨h.vanish 2,?_,?_,hs⟩
  · exact h.nonzero ha hr 3 isOpen_Iio ⟨-1,show (-1:ℝ) < 0 by norm_num⟩
  · exact h.nonzero ha hr 3 isOpen_Ioi ⟨1,show (0:ℝ) < 1 by norm_num⟩

lemma at_zero : withH s A 0 = h.curve.e 0 / 2 := by
  have he : (∫ u, A u * H (line s u) 0) = shifted s A 2 0 / 2 := by
    rw [shifted,← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by simp [waveFn,H_zero,mul_div_assoc]
  rw [withH,he,Complex.div_ofNat_re]
  rfl

lemma curve_diff (w : ℝ) :
    (∫ u, A u * diff (line s u) w).re = h.curve.remainder w := by
  have e (u : ℝ) : A u * diff (line s u) w =
      (waveFn s A 0 w u - waveFn s A 0 0 u)/(w:ℂ) - waveFn s A 1 0 u := by
    simp [waveFn,diff,mul_sub,← mul_div_assoc]
  simp_rw [e]
  have hi : Integrable (fun u => (waveFn s A 0 w u - waveFn s A 0 0 u)/(w:ℂ)) :=
    ((h.wave_int 0 w).sub (h.wave_int 0 0)).div_const _
  rw [integral_sub hi (h.wave_int 1 0),
    integral_div,integral_sub (h.wave_int 0 w) (h.wave_int 0 0),
    Complex.sub_re,Complex.div_ofReal_re,Complex.sub_re]
  change ((shifted s A 0 w).re - (shifted s A 0 0).re) / w - (shifted s A 1 0).re = _
  simp [Curve.remainder,Curve.slope0,curve]

end Signal

end Kernel

end Subthree.Marginal.Extreme
