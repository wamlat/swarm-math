import Subthree.GridSample

/-! Convert the total error allowance to an integer. Both
multiplication errors and the final coordinate rounding are paid
for by this one number. -/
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

namespace Round
open Tables Tables.Packed

def result (q m f : ℕ) :=
  (Packed.den*upper q*m*f)/(D^3) + (Packed.den*q)/(250000000*D) + 5

def value (q m f : ℕ) := slack q + val (upper q)*(val m * val f)

lemma floor_bounds (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ)+1 := by
  constructor
  · rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self a b
  linarith only [(abs_le.mp (floor_val a b hb)).2]

lemma scale_eq (q m f : ℕ) :
    value q m f * Packed.den =
      ((Packed.den*upper q*m*f:ℕ):ℝ)/(D^3:ℕ) +
        ((Packed.den*q:ℕ):ℝ)/(250000000*D:ℕ) + 3 := by
  have hd := D_pos
  have hp := Packed.den_pos
  unfold value slack val
  push_cast
  field_simp
  ring

lemma bounds (q m f : ℕ) : value q m f ≤ above (result q m f) ∧
    above (result q m f) ≤ value q m f + 2/(Packed.den:ℝ) := by
  have ha := floor_bounds (Packed.den*upper q*m*f) _ (by decide : 0 < D^3)
  have hb := floor_bounds (Packed.den*q) _ (by decide : 0 < 250000000*D)
  rw [above,le_div_iff₀ Packed.den_pos,div_le_iff₀ Packed.den_pos,add_mul,
    div_mul_cancel₀ _ Packed.den_pos.ne',scale_eq,result,Nat.cast_add,Nat.cast_add,
    Nat.cast_ofNat]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

end Round

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
