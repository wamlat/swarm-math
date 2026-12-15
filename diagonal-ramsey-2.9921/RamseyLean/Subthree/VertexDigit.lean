import Subthree.WeightRound

/-! Conversion from the working precision to the precision of the
integer dot products. -/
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

def raw (q x : ℕ) :=
  Packed.bias*D^2 + q*x*Packed.den - q*center*Packed.den
def code (q x : ℕ) := raw q x / D^2

lemma identity (q x : ℕ) :
    ((Packed.bias*D^2 + q*x*Packed.den:ℕ):ℝ) - (q*center*Packed.den:ℕ) =
      ((Packed.bias:ℝ) + val q*read x*Packed.den)*(D:ℝ)^2 := by
  have hd := D_pos
  rw [val,read]
  push_cast
  field_simp
  ring

variable {q x : ℕ}

lemma safe (h : |val q*read x| ≤ 28) :
    q*center*Packed.den ≤ Packed.bias*D^2+q*x*Packed.den := by
  have hh : 0 ≤ (Packed.bias:ℝ)+val q*read x*Packed.den := by
    norm_num [Packed.bias,Packed.den]
    linarith only [(abs_le.mp h).1]
  have hi := sub_nonneg.mp ((identity q x).symm ▸
    (mul_nonneg hh (sq_nonneg (D:ℝ))) :
      0 ≤ ((Packed.bias*D^2 + q*x*Packed.den:ℕ):ℝ) - (q*center*Packed.den:ℕ))
  exact_mod_cast hi

lemma exact_raw (h : |val q*read x| ≤ 28) :
    (raw q x:ℝ)/(D^2:ℕ) = (Packed.bias:ℝ) + val q*read x*Packed.den := by
  rw [raw,Nat.cast_sub (safe h),identity,Nat.cast_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ D_pos.ne')]

lemma error (h : |val q*read x| ≤ 28) :
    |val q*read x - Packed.signed (code q x)| ≤ 1/(Packed.den:ℝ) := by
  have hf := floor_val (raw q x) _ (by decide : 0 < D^2)
  rw [exact_raw h] at hf
  rw [Packed.signed,sub_div' Packed.den_pos.ne',abs_div,abs_of_pos Packed.den_pos]
  apply div_le_div_of_nonneg_right _ Packed.den_pos.le
  rw [code]
  convert hf using 2
  ring

lemma small (h : |val q*read x| ≤ 28) : code q x < Packed.limit := by
  have he := (abs_le.mp (error h)).1
  have hp := (abs_le.mp h).2
  have hi : (code q x:ℝ) < Packed.limit := by
    simp only [Packed.signed,Packed.bias,Packed.limit,Packed.den,Nat.cast_pow,Nat.cast_ofNat] at he ⊢
    linarith only [he,hp]
  exact_mod_cast hi

end Digit

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
