import Subthree.HeatExpansion

/-! Transforms of the two one-sided exponentials. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def leftHalf (p : ℝ) := (Set.Iic (0:ℝ)).indicator (fun y => exp (p*y))
def rightHalf (p : ℝ) := (Set.Ioi (0:ℝ)).indicator (fun y => exp (-p*y))

variable {p : ℝ}

lemma left_int (hp : 0 < p) : Integrable (leftHalf p) :=
  (integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_exp_mul_Iic hp 0)

lemma right_int (hp : 0 < p) : Integrable (rightHalf p) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0)

lemma encode_half (p u : ℝ) (S : Set ℝ) (hs : MeasurableSet S) :
    encode (S.indicator (fun y => exp (p*y))) u =
      ∫ y in S, Complex.exp (((p:ℂ)-freq u)*y) := by
  rw [encode,← integral_indicator hs]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy : y ∈ S
  · simp only [Set.indicator_of_mem hy,Complex.ofReal_exp,oscillation,← Complex.exp_add]
    congr 1
    unfold freq
    push_cast
    ring
  simp [hy]

lemma encode_left (hp : 0 < p) (u : ℝ) :
    encode (leftHalf p) u = 1 / ((p:ℂ)-freq u) := by
  have he : 0 < ((p:ℂ)-freq u).re := by simpa [freq] using hp
  rw [leftHalf,encode_half p u _ measurableSet_Iic,integral_exp_mul_complex_Iic he]
  simp

lemma encode_right (hp : 0 < p) (u : ℝ) :
    encode (rightHalf p) u = 1 / ((p:ℂ)+freq u) := by
  have he : (((-p:ℝ):ℂ)-freq u).re < 0 := by simpa [freq] using hp
  rw [rightHalf,encode_half (-p) u _ measurableSet_Ioi,integral_exp_mul_complex_Ioi he]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,Complex.ofReal_neg,← neg_add',
    neg_div_neg_eq]


end Inverse

end Subthree.Marginal.Extreme
