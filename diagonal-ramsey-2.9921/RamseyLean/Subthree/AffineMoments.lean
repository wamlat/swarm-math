import Subthree.AffineLikelihood

/-! The log likelihood under the new law is a quadratic polynomial in a standard normal. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
variable {I : Type} [Fintype I] {b : ℝ}

def fee (b : ℝ) := (b^2-1)/2 - log b

lemma log_ratio (hb : 0 < b) (s x : ℝ) :
    log (ratio b s (aff b s x)) =
      ((b^2-1)/2)*x^2 + (b^3*s)*x + ((b^2*s)^2/2 - log b) := by
  rw [ratio,Real.log_mul (by positivity) (exp_pos _).ne',Real.log_exp,Real.log_inv,aff]
  field_simp
  ring

lemma square : HasMean (gaussianReal 0 1) (fun x => x^2) 1 :=
  ⟨Integrable.of_integral_ne_zero (Subthree.Regular.Normal.second.trans_ne one_ne_zero),
    Subthree.Regular.Normal.second⟩

lemma first : HasMean (gaussianReal 0 1) (fun x => x) 0 := by
  constructor
  · apply ((HasMean.const (gaussianReal 0 1) 1).add square).finite.mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|x| - 1),sq_abs x]
  exact integral_id_gaussianReal

lemma log_mean (hb : 0 < b) (s : ℝ) :
    HasMean (gaussianReal 0 1) (fun x => log (ratio b s (aff b s x)))
      (fee b + (b^2*s)^2/2) := by
  have hu := ((square.scale ((b^2-1)/2)).add (first.scale (b^3*s))).add
    (HasMean.const _ ((b^2*s)^2/2 - log b))
  exact hu.congr (fun x => (log_ratio hb s x).symm) (by unfold fee; ring)

lemma fee_bound (hb : 0 < b) {ε : ℝ} (he : 0 < ε) (h : ε ≤ b^2) :
    fee b ≤ (b^2-1)^2 / (2*ε) := by
  have ht := Real.log_le_sub_one_of_pos (by positivity : 0 < (b^2)⁻¹)
  rw [Real.log_inv,Real.log_pow,Nat.cast_ofNat] at ht
  apply le_trans _ (div_le_div_of_nonneg_left (sq_nonneg (b^2-1))
    (by positivity : 0 < 2*ε) (mul_le_mul_of_nonneg_left h (by norm_num)))
  unfold fee
  have heq : (b^2-1)^2/(2*b^2) = ((b^2-1)+((b^2)⁻¹-1))/2 := by field_simp; ring
  rw [heq]
  linarith

end Normal
end Subthree.Ent
