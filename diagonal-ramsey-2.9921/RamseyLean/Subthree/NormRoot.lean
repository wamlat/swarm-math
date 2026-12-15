import Subthree.IntegerRoot

/-! Magnitudes of signed complex values, with a common denominator. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

namespace Vertex

namespace Root

variable {a b : ℕ} {q : ℝ} {z : ℂ}

lemma sq_scaled (hq : 0 < q) (hr : |z.re| = (a:ℝ)/q) (hi : |z.im| = (b:ℝ)/q) :
    (‖z‖ * q)^2 = (a:ℝ)^2 + (b:ℝ)^2 := by
  rw [mul_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← sq,← sq,
    ← sq_abs z.re,← sq_abs z.im,hr,hi,div_pow,div_pow,← add_div,
    div_mul_cancel₀ _ (pow_ne_zero _ hq.ne')]

theorem upper (hq : 0 < q) (hr : |z.re| = (a:ℝ)/q) (him : |z.im| = (b:ℝ)/q) :
    ‖z‖ ≤ (hi a b:ℝ)/q := by
  rw [le_div_iff₀ hq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_scaled hq hr him]
  exact_mod_cast hi_sq a b

lemma lower (hq : 0 < q) (hr : |z.re| = (a:ℝ)/q) (him : |z.im| = (b:ℝ)/q) :
    (lo a b:ℝ)/q ≤ ‖z‖ := by
  rw [div_le_iff₀ hq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_scaled hq hr him]
  exact_mod_cast lo_sq a b

def modulus (p : Point) := hi (delta p.r center) (delta p.i center)

lemma abs_read (x : ℕ) : |read x| = val (delta x center) := by
  rw [read,abs_div,abs_of_pos D_pos,distance,val]

lemma modulus_ok (p : Point) : ‖p.v‖ ≤ val (modulus p) :=
  upper D_pos (by rw [Point.re,abs_read]; rfl) (by rw [Point.im,abs_read]; rfl)

lemma freq_ok (p : Freq) : ‖p.z‖ ≤ val (hi p.r p.i) :=
  upper D_pos (by rw [Freq.re,abs_of_nonneg (val_pos _)]; rfl)
    (by rw [Freq.im,abs_of_nonneg (val_pos _)]; rfl)

end Root

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
