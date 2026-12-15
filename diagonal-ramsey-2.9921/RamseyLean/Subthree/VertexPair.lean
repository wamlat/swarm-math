import Subthree.VertexDigit

/-! Two packed coordinates for each complex table entry. -/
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

namespace Digit
open Tables

structure Sample where
  r : ℕ
  i : ℕ

def Sample.v (t : Sample) :=
  (Packed.signed t.r:ℂ) + (Packed.signed t.i:ℂ)*Complex.I
def Sample.Small (t : Sample) := t.r < Packed.limit ∧ t.i < Packed.limit
def store (q : ℕ) (p : Point) : Sample := ⟨code q p.r,code q p.i⟩

lemma Sample.re (t : Sample) : t.v.re = Packed.signed t.r := by simp [v]
lemma Sample.im (t : Sample) : t.v.im = Packed.signed t.i := by simp [v]

variable {q : ℕ} {p : Point}

lemma fits (hp : ‖p.v‖ ≤ 28) (hq : val q ≤ 1) :
    |val q*read p.r| ≤ 28 ∧ |val q*read p.i| ≤ 28 := by
  rw [abs_mul,abs_mul,abs_of_nonneg (val_pos _),← Point.re,← Point.im]
  exact ⟨(mul_le_of_le_one_left (abs_nonneg _) hq).trans ((Complex.abs_re_le_norm _).trans hp),
    (mul_le_of_le_one_left (abs_nonneg _) hq).trans ((Complex.abs_im_le_norm _).trans hp)⟩

theorem store_small (hp : ‖p.v‖ ≤ 28) (hq : val q ≤ 1) : (store q p).Small :=
  ⟨small (fits hp hq).1,small (fits hp hq).2⟩

theorem store_error (hp : ‖p.v‖ ≤ 28) (hq : val q ≤ 1) :
    ‖(val q:ℂ)*p.v - (store q p).v‖ ≤ 2/(Packed.den:ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    Point.re,Point.im,Sample.re,Sample.im]
  exact (add_le_add (error (fits hp hq).1) (error (fits hp hq).2)).trans_eq (by ring)

lemma weighted_error {ξ : ℂ} {w : ℝ} (hp : ‖p.v‖ ≤ 28) (hq : val q ≤ 1)
    (he : ‖ξ-p.v‖ ≤ 1/250000000) (hw : |w - val q| ≤ 1/10^18) (hξ : ‖ξ‖ ≤ 27) :
    ‖(w:ℂ)*ξ - (store q p).v‖ ≤ val q/250000000 + 3/(Packed.den:ℝ) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((val q:ℂ)*p.v) _).trans
  apply (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ ((val q:ℂ)*ξ) _)
    (store_error hp hq)).trans
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_of_nonneg (val_pos _)]
  apply (add_le_add (add_le_add (mul_le_mul hw hξ (norm_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_left he (val_pos _))) le_rfl).trans
  norm_num [Packed.den]
  linarith

end Digit

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
