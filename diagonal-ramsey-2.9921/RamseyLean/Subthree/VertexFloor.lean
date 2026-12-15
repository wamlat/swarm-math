import Subthree.VertexIntegers

/-! Rounding the two coordinates of the exponent. The phase
may have either sign. -/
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

lemma input_re (x y : ℕ) (s : Bool) : (input x y s).re = shift x := by
  cases s <;> simp [input,arg]
lemma input_im (x y : ℕ) (s : Bool) :
    (input x y s).im = if s then -val y else val y := by
  cases s <;> simp [input,arg]

lemma signed_floor (a b : ℕ) :
    |((a:ℝ)-b)/(D:ℝ)^2 - (if a < b then -val (delta a b/D) else val (delta a b/D))| ≤
      1/(D:ℝ) := by
  have hh := scaled_floor (delta a b) 1 zero_lt_one
  simp only [Nat.cast_one,one_mul] at hh
  rw [← distance] at hh
  split
  · rename_i h
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le : (a:ℝ) ≤ b)),
      neg_div] at hh
    rw [abs_le] at hh ⊢
    constructor <;> linarith only [hh.1,hh.2]
  rename_i h
  rwa [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le_of_not_gt h : (b:ℝ) ≤ a))] at hh

def raw (a b : ℕ) (g u : Point) (q : Phase) :=
  input (X a b g u) (Y a b g u q) (flip a b g u q)

variable {a b : ℕ} {z : ℂ} {c : ℝ} {g u : Point} {q : Phase}

lemma imag_bound (a b : ℕ) (g u : Point) (q : Phase) :
    |(combined a b g u q).im - (raw a b g u q).im| ≤ 1/(D:ℝ) := by
  rw [im_num,raw,input_im,Y,flip]
  simpa only [decide_eq_true_eq] using signed_floor (plus a b g u q) (minus a b q)

namespace Correct
variable (h : Correct a b g u q z c)
include h

lemma real_bound :
    |(combined a b g u q).re - (raw a b g u q).re| ≤ 32/(D:ℝ) := by
  have he := re_num a b g u q
  have hh : used a b g u ≤ top a b := by
    have hp : 0 ≤ ((top a b:ℝ)-used a b g u)/(D:ℝ)^2 := by
      rw [← he]
      linarith only [h.combined_re]
    have hd := D_pos
    have hl := sub_nonneg.mp ((le_div_iff₀ (by positivity : 0 < (D:ℝ)^2)).mp hp
      |> fun ht => (zero_mul _).symm.trans_le ht)
    exact_mod_cast hl
  have hr := scaled_floor (top a b - used a b g u) 32 (by decide)
  rw [Nat.cast_sub hh,Nat.cast_ofNat,← he] at hr
  rw [raw,input_re,shift,X]
  rw [abs_le] at hr ⊢
  constructor <;> linarith only [hr.1,hr.2]

end Correct

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
