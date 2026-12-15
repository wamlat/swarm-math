import Subthree.Windows
import Subthree.Bridge

/-! Two generating inequalities from the same price on marked tuples.
For c = 1 we take the difference before applying the price. Subtracting
two bounds on separate expectations would not give this estimate. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real Finset Filter MeasureTheory
open scoped ENNReal

lemma power_series {x y c : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hc : c ≤ 1) :
    (∑' k : ℕ, ENNReal.ofReal (1/(k.factorial:ℝ)) * ENNReal.ofReal (y^k-c*x^k)) =
      ENNReal.ofReal (exp y - c*exp x) := by
  have ht : HasSum (fun k : ℕ => 1/(k.factorial:ℝ) * (y^k-c*x^k)) (exp y - c*exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    convert (NormedSpace.expSeries_div_hasSum_exp y).sub
      ((NormedSpace.expSeries_div_hasSum_exp x).mul_left c) using 1
    funext n
    ring
  have hn (k : ℕ) : 0 ≤ 1/(k.factorial:ℝ) * (y^k-c*x^k) := by
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr ((mul_le_of_le_one_left (pow_nonneg hx _) hc).trans
      (pow_le_pow_left₀ hx hxy _))
  rw [← ht.tsum_eq,ENNReal.ofReal_tsum_of_nonneg hn ht.summable]
  exact tsum_congr (fun _ => (ENNReal.ofReal_mul (by positivity)).symm)

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]

namespace Window
variable {B : Window Ω M} {μ : Measure Ω} {a : Model Ω M} {j : Bool} {t c : ℝ} {f g : M → ℝ}

def mon (B : Window Ω M) (f g : M → ℝ) (c : ℝ) (k : ℕ) (w : Ω) :=
  (((B.points w).tuples k).map fun x => ENNReal.ofReal (diff f g c x)).sum

theorem Prices.term_bound (hp : B.Prices μ a j t) (k : ℕ)
    (h : Increase f g c) (hm : Measurable f) (hm' : Measurable g)
    (hf : Integrable (fun x => exp (a.B j t x) * f x) B.intensity)
    (hg : Integrable (fun x => exp (a.B j t x) * g x) B.intensity) :
    (∫⁻ w, ENNReal.ofReal (branch a j t w)*B.mon f g c k w ∂μ) ≤
      ENNReal.ofReal (a.cost (.deleted j t)) *
      ENNReal.ofReal ((B.weigh (a.B j t) g)^k-c*(B.weigh (a.B j t) f)^k) := by
  have hh := hp k _ (measurable_diff (c := c) k hm hm')
  simp_rw [Tally.sum] at hh
  rw [← B.integrate k h hf hg]
  exact hh

theorem Prices.generating (hp : B.Prices μ a j t)
    (h : Increase f g c) (hm : Measurable f) (hm' : Measurable g)
    (hf : Integrable (fun x => exp (a.B j t x) * f x) B.intensity)
    (hg : Integrable (fun x => exp (a.B j t x) * g x) B.intensity) :
    Bound μ (fun w => branch a j t w * ((B.points w).grow g-c*(B.points w).grow f))
      (a.cost (.deleted j t) * (exp (B.weigh (a.B j t) g)-c*exp (B.weigh (a.B j t) f))) := by
  let factor := fun k : ℕ => ENNReal.ofReal (1/(k.factorial:ℝ))
  let F := fun k w => factor k * (ENNReal.ofReal (branch a j t w) * B.mon f g c k w)
  have he (k) : Measurable (F k) :=
    measurable_const.mul ((branch_meas a j t).ennreal_ofReal.mul (B.meas k _
      (measurable_diff k hm hm')))
  have hmj (w) : ENNReal.ofReal (branch a j t w *
      ((B.points w).grow g-c*(B.points w).grow f)) ≤ ∑' k, F k w := by
    rw [ENNReal.ofReal_mul (show 0 ≤ branch a j t w from payoff_nn ..)]
    apply (mul_le_mul_right (h.expand (B.points w)) _).trans_eq
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr (fun k => mul_left_comm _ _ _)
  apply (lintegral_mono (μ := μ) hmj).trans
  rw [lintegral_tsum (fun k => (he k).aemeasurable),ENNReal.ofReal_mul (a.cost_nonneg _)]
  have hx : 0 ≤ B.weigh (a.B j t) f :=
    integral_nonneg fun x => mul_nonneg (exp_pos _).le (h.nn x)
  have hxy : B.weigh (a.B j t) f ≤ B.weigh (a.B j t) g :=
    integral_mono hf hg (fun x => mul_le_mul_of_nonneg_left (h.le x) (exp_pos _).le)
  rw [← power_series hx hxy h.hi,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  unfold F factor
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_left_comm]
  exact mul_le_mul_right (hp.term_bound k h hm hm' hf hg) _

theorem Prices.full (hp : B.Prices μ a j t) (hm : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hg : Integrable (fun x => exp (a.B j t x) * g x) B.intensity) :
    Bound μ (fun w => branch a j t w * (B.points w).grow g)
      (a.cost (.deleted j t) * exp (B.weigh (a.B j t) g)) := by
  have h : Increase g g 0 := ⟨hn,fun _ => le_rfl,le_rfl,zero_le_one⟩
  simpa only [zero_mul,sub_zero] using hp.generating h hm hm hg hg

end Window
end Subthree.Poisson

