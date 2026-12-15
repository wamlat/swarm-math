import Subthree.CumulantResidual

/-! Nonnegative integer arithmetic for an exponential polynomial.
Group the terms by the residue of the degree modulo four so that the
same polynomial handles the real and imaginary axes. -/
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

def D : ℕ := 10^27
def den : ℕ := (31:ℕ).factorial * D^31
def val (x : ℕ) : ℝ := (x:ℝ) / D
def c (j : ℕ) := (31:ℕ).factorial / j.factorial * D^(31-j)

def part (x j : ℕ) := x^j*(
    c (4*0+j) + x^4*(
    c (4*1+j) + x^4*(
    c (4*2+j) + x^4*(
    c (4*3+j) + x^4*(
    c (4*4+j) + x^4*(
    c (4*5+j) + x^4*(
    c (4*6+j) + x^4*(
    c (4*7+j)))))))))

lemma D_pos : 0 < (D:ℝ) := by norm_num [D]
lemma den_pos : 0 < (den:ℝ) := by
  have hp := D_pos
  have h : 0 < (31:ℕ).factorial := Nat.factorial_pos _
  rw [den,Nat.cast_mul,Nat.cast_pow]
  positivity

lemma val_pos (x : ℕ) : 0 ≤ val x := div_nonneg (Nat.cast_nonneg _) D_pos.le

lemma val_bound {x : ℕ} (h : x ≤ 2*D) : val x ≤ 2 := by
  rw [val,div_le_iff₀ D_pos]
  exact_mod_cast h

lemma part_sum (x j : ℕ) :
    part x j = ∑ i ∈ Finset.range 8, c (4*i+j)*x^(4*i+j) := by
  simp only [part,Finset.sum_range_succ,Finset.sum_range_zero]
  ring

lemma term_eq (x : ℕ) {i : ℕ} (hi : i ≤ 31) :
    ((c i*x^i:ℕ):ℝ)/den = val x^i/(i.factorial:ℝ) := by
  have hp := D_pos
  have hf : 0 < (i.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hg : 0 < ((31:ℕ).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have he : (D:ℝ)^(31-i)*(D:ℝ)^i = (D:ℝ)^31 := by rw [← pow_add,Nat.sub_add_cancel hi]
  rw [c,den,val]
  push_cast
  rw [Nat.cast_div_charZero (Nat.factorial_dvd_factorial hi)]
  field_simp
  rw [← he,mul_assoc,← mul_pow,mul_div_cancel₀ _ hp.ne']

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
