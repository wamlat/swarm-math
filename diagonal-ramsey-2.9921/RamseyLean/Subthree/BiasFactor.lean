import Subthree.BiasTransform

/-! Every count moment has unchanged mean under every Gaussian tilt. Summing in the count parameter separates both exponentials. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}

theorem PairLaw.factor (h : PairLaw ν N Z v) (hm : Mixed (moments ν N Z) C)
    (r : ℕ) (t : ℝ) : transform ν N Z r t = (∫ ω, N ω^r ∂ν) * mgf Z ν t := by
  have hh := (h.recursion hm).flat h.positive h.first_small h.below r t
  rw [tilted_eq] at hh
  rw [h.normal,← div_eq_iff (exp_pos _).ne']
  simpa only [tilted,weight,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,
    exp_zero,div_one,mul_one] using hh

variable [IsProbabilityMeasure ν]

lemma Entire.series (h : Entire ν X) (u : ℝ) :
    HasSum (fun r : ℕ => (u^r / r.factorial)*(∫ ω, X ω^r ∂ν)) (mgf X ν u) := by
  simpa only [one_mul,mgf] using h.weighted_sum (memLp_const (1:ℝ)) u

theorem PairLaw.product (h : PairLaw ν N Z v) (hm : Mixed (moments ν N Z) C)
    (u t : ℝ) : (∫ ω, exp (u*N ω)*exp (t*Z ω) ∂ν) = mgf N ν u * mgf Z ν t := by
  have hg := h.count.weighted_sum (h.regular.exp_lp t) u
  have hf := h.factor hm
  unfold transform at hf
  simp only [mul_comm (exp (t*Z _)) _,hf] at hg
  exact hg.unique (((h.count.series u).mul_right (mgf Z ν t)).congr_fun
    fun _ => (mul_assoc _ _ _).symm)

end Subthree.Frob.Loeb.Bias
