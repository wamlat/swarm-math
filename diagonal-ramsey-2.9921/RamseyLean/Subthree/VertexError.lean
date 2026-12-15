import Subthree.VertexFloor

/-! From the exponent to the rounded transform, including the
argument reduction of the phase. -/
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

def point (a b : ℕ) (g u : Point) (q : Phase) :=
  eval (X a b g u) (Y a b g u q) (flip a b g u q)

lemma cost_bound {y : ℕ} (hy : val y ≤ 3000000) : val (cost y) ≤ 3/10000000000 := by
  have hu : y/period ≤ 3000000 := by
    have he : y ≤ 3000000*D := by
      rw [val,div_le_iff₀ D_pos] at hy
      exact_mod_cast hy
    exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self y period).trans
      (he.trans (Nat.mul_le_mul_left _ (show D ≤ period by decide)))) (by decide)
  have hh : ((y/period:ℕ):ℝ) ≤ 3000000 := by exact_mod_cast hu
  rw [cost]
  split
  · norm_num [val,D]
  rw [val,div_le_iff₀ D_pos]
  push_cast
  norm_num [D]
  linarith only [hh]

lemma exp_five {x : ℝ} (h : x ≤ 5) : exp x ≤ 243 := by
  have he := Real.exp_nat_mul 1 5
  rw [Nat.cast_ofNat,mul_one] at he
  apply (Real.exp_le_exp.mpr h).trans
  rw [he]
  exact (pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_three.le 5).trans_eq (by norm_num)

variable {a b : ℕ} {z : ℂ} {c : ℝ} {g u : Point} {q : Phase}

namespace Correct
variable (h : Correct a b g u q z c)
include h

lemma coord_error : ‖combined a b g u q - raw a b g u q‖ ≤ 33/(D:ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im]
  exact (add_le_add h.real_bound (imag_bound _ _ _ _ _)).trans_eq (by ring)

lemma raw_re : (raw a b g u q).re ≤ 5 := by
  have he := (Complex.abs_re_le_norm _).trans h.coord_error
  rw [Complex.sub_re] at he
  have hh : (33:ℝ)/D ≤ 1/4 := by norm_num [D]
  linarith only [(abs_le.mp he).1,h.combined_re,hh]

lemma phase_cap : val (Y a b g u q) ≤ 3000000 := by
  have he : |(raw a b g u q).im| = val (Y a b g u q) := by
    rw [raw,input_im]
    split <;> simp [abs_of_nonneg (val_pos _)]
  rw [← he]
  apply (Complex.abs_im_le_norm _).trans
  apply (norm_le_norm_sub_add _ (combined a b g u q)).trans
  rw [norm_sub_rev]
  have hh : (33:ℝ)/D ≤ 1 := by norm_num [D]
  linarith only [h.coord_error,hh,h.combined_norm]

lemma arg_error : ‖exactArg a b z c q - raw a b g u q‖ ≤ 13/1000000000000 := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (combined a b g u q) _).trans
  rw [norm_sub_rev (exactArg _ _ _ _ _)]
  apply (add_le_add h.error h.coord_error).trans
  norm_num [D]

theorem point_error : ‖Complex.exp (exactArg a b z c q) - (point a b g u q).v‖ ≤
    1/250000000 := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (raw a b g u q)) _).trans
  have ha := (exp_lip (exp_five h.raw_re) (exp_five (h.exact_re.trans (by norm_num)))).trans
    (mul_le_mul_of_nonneg_left h.arg_error (by norm_num))
  have hb := (eval_error (X a b g u) _ (flip a b g u q)).trans (cost_bound h.phase_cap)
  exact (add_le_add ha hb).trans (by norm_num)

end Correct

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
