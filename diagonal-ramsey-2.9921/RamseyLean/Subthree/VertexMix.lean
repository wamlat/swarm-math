import Subthree.VertexDomain

/-! Mix the two cumulants using the given variance masses and
add the phase. The error is bounded by the total variance times
the per-cumulant tolerance. -/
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

structure Phase where
  pos : ℕ
  neg : ℕ

def Phase.v (q : Phase) := ((q.pos:ℝ)-q.neg)/D

def combined (a b : ℕ) (g u : Point) (q : Phase) : ℂ :=
  (val a:ℂ)*g.v + (val b:ℂ)*u.v + (q.v:ℂ)*Complex.I

def exactArg (a b : ℕ) (z : ℂ) (c : ℝ) (q : Phase) : ℂ :=
  Data.cgf ⟨val a,val b,c⟩ z + (q.v:ℂ)*Complex.I

variable {a b : ℕ} {z : ℂ} {c : ℝ} {g u : Point} {q : Phase}

structure Correct (a b : ℕ) (g u : Point) (q : Phase) (z : ℂ) (c : ℝ) : Prop where
  domain : Domain z a b
  scale : c ∈ Icc (0:ℝ) 1
  phase : |q.v| ≤ 256
  gauss : ‖g.v - H z 0‖ ≤ val prec
  other : ‖u.v - H z c‖ ≤ val prec

namespace Correct
variable (h : Correct a b g u q z c)
include h

lemma error : ‖combined a b g u q - exactArg a b z c q‖ ≤ 1/80000000000 := by
  rw [combined,exactArg,Data.cgf,add_sub_add_right_eq_sub,add_sub_add_comm,← mul_sub,← mul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg (val_pos a),Complex.norm_of_nonneg (val_pos b)]
  apply (add_le_add (mul_le_mul_of_nonneg_left h.gauss (val_pos _))
    (mul_le_mul_of_nonneg_left h.other (val_pos _))).trans
  rw [← add_mul,prec_lt]
  linarith only [h.domain.mass]

lemma exact_re : (exactArg a b z c q).re ≤ 9/2 := by
  simpa only [exactArg,Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
    using h.domain.real h.scale

lemma exact_norm : ‖exactArg a b z c q‖ ≤ 2700000 := by
  rw [exactArg,Data.cgf]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_of_nonneg (val_pos a),
    Complex.norm_of_nonneg (val_pos b),Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h.domain.norm start) (val_pos _))
    (mul_le_mul_of_nonneg_left (h.domain.norm h.scale) (val_pos _))) h.phase).trans
  linarith only [h.domain.mass]

lemma combined_re : (combined a b g u q).re ≤ 19/4 := by
  have he := (Complex.abs_re_le_norm _).trans h.error
  rw [Complex.sub_re] at he
  linarith only [(abs_le.mp he).2,h.exact_re]

lemma combined_norm : ‖combined a b g u q‖ ≤ 2800000 := by
  apply (norm_le_norm_sub_add _ (exactArg a b z c q)).trans
  linarith only [h.error,h.exact_norm]
end Correct

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
