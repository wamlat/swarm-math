import Subthree.ExponentialHalf

/-! Two rates on each half-line suffice for the elementary fractions.
The coefficient of the fast exponential on the right may have either sign. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def halves (p a b c d x : ℝ) :=
  a*leftHalf (1/2) x + b*rightHalf (1/2) x + c*leftHalf p x + d*rightHalf p x

variable {p a b c d : ℝ}

lemma rate_pos {p : ℝ} (hp : 1/2 < p) : 0 < p := by linarith

lemma halves_int (hp : 1/2 < p) (a b c d : ℝ) : Integrable (halves p a b c d) :=
  ((((left_int (by norm_num : (0:ℝ)<1/2)).const_mul a).add
    ((right_int (by norm_num : (0:ℝ)<1/2)).const_mul b)).add
    ((left_int (rate_pos hp)).const_mul c)).add ((right_int (rate_pos hp)).const_mul d)

lemma halves_left (p a b c d : ℝ) {x : ℝ} (hx : x < 0) :
    exp (-x/2)*halves p a b c d x = a + c*exp ((p-1/2)*x) := by
  have he : exp (-x/2)*exp (1/2*x) = 1 := by
    rw [← exp_add,show -x/2+1/2*x = 0 by ring,exp_zero]
  have hh : exp (-x/2)*exp (p*x) = exp ((p-1/2)*x) := by rw [← exp_add]; congr 1; ring
  simp only [halves,leftHalf,rightHalf,Set.indicator_of_mem (Set.mem_Iic.mpr hx.le),
    Set.indicator_of_notMem (show x ∉ Set.Ioi (0:ℝ) from not_lt.mpr hx.le)]
  linear_combination a*he + c*hh

lemma halves_right (hp : 1/2 < p) (hb : 0 ≤ b) (hd : 0 ≤ b+d) (a c : ℝ)
    {x : ℝ} (hx : 0 < x) : 0 ≤ halves p a b c d x := by
  have he : exp (-p*x) ≤ exp (-(1/2)*x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hp.le) hx.le)
  simp only [halves,leftHalf,rightHalf,Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
    Set.indicator_of_notMem (show x ∉ Set.Iic (0:ℝ) from not_le.mpr hx)]
  linarith only [mul_nonneg hd (exp_pos (-p*x)).le,mul_le_mul_of_nonneg_left he hb]

lemma halves_tail (hp : 1/2 < p) (hb : 0 ≤ b) (hc : c ≤ 0) (hd : 0 ≤ b+d) (a : ℝ) :
    Tail (halves p a b c d) := by
  refine ⟨halves_int hp _ _ _ _,?_,fun _ hx => halves_right hp hb hd a c hx⟩
  intro x y hxy hy
  rw [halves_left _ _ _ _ _ hy,halves_left _ _ _ _ _ (hxy.trans_lt hy)]
  exact add_le_add_right (mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hp.le))) hc) _

lemma encode_halves (hp : 1/2 < p) (a b c d u : ℝ) :
    encode (halves p a b c d) u = (a:ℂ)/(1/2-freq u) + (b:ℂ)/(1/2+freq u) +
      (c:ℂ)/((p:ℂ)-freq u) + (d:ℂ)/((p:ℂ)+freq u) := by
  have hh : (0:ℝ)<1/2 := by norm_num
  have ha := (left_int hh).const_mul a
  have hb := (right_int hh).const_mul b
  have hc := (left_int (rate_pos hp)).const_mul c
  have hd := (right_int (rate_pos hp)).const_mul d
  unfold halves
  erw [encode_add ((ha.add hb).add hc) hd,encode_add (ha.add hb) hc,encode_add ha hb]
  simp only [encode_mul,encode_left hh,encode_right hh,encode_left (rate_pos hp),
    encode_right (rate_pos hp),Complex.ofReal_div,Complex.ofReal_one,mul_one_div]
  norm_num


end Inverse

end Subthree.Marginal.Extreme
