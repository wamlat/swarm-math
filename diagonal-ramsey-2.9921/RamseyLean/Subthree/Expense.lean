import Subthree.Generating

/-! Elementary calculus of upper bounds for a fixed colour. Convexity
of the exponential with the two normalizing constants yields the required
geometric mean, including when one weight is zero. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real Finset Filter MeasureTheory
open scoped ENNReal Topology
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {F G : Ω → ℝ} {x y c β : ℝ}

namespace Bound

lemma mono (h : Bound μ F x) (hF : ∀ w, G w ≤ F w) (hp : x ≤ y) : Bound μ G y :=
  (lintegral_mono (fun w => ENNReal.ofReal_mono (hF w))).trans (h.trans (ENNReal.ofReal_mono hp))

lemma ae_mono (h : Bound μ F x) (hF : G ≤ᵐ[μ] F) (hp : x ≤ y) : Bound μ G y :=
  (lintegral_mono_ae (hF.mono fun _ hw => ENNReal.ofReal_mono hw)).trans
    (h.trans (ENNReal.ofReal_mono hp))

lemma mul (h : Bound μ F x) (hc : 0 ≤ c) :
    Bound μ (fun w => c * F w) (c*x) := by
  unfold Bound
  simp only [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right h _

lemma add (h : Bound μ F x) (k : Bound μ G y) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : Measurable F) : Bound μ (fun w => F w + G w) (x+y) := by
  unfold Bound
  apply (lintegral_mono (fun w => (show ENNReal.ofReal (F w+G w) ≤ _ from ENNReal.ofReal_add_le))).trans
  rw [lintegral_add_left hm.ennreal_ofReal,ENNReal.ofReal_add hx hy]
  exact add_le_add h k

end Bound

def pay (χ : Ω → Bool) (j : Bool) (F : Ω → ℝ) (w : Ω) :=
  payoff (some j) (χ w) (F w)

omit [MeasurableSpace Ω] in
lemma pay_eq (χ : Ω → Bool) (j : Bool) (F : Ω → ℝ) (w : Ω) :
    pay χ j F w = if j = χ w then exp (F w) else 0 := by
  simp [pay,payoff]

lemma pay_comb {χ : Ω → Bool} {j : Bool} (hm : Measurable χ)
    (hb : β ∈ Set.Icc (0:ℝ) 1) (hf : Measurable F)
    (h : Bound μ (pay χ j F) (exp x)) (k : Bound μ (pay χ j G) (exp y)) :
    Bound μ (pay χ j (fun w => β*F w + (1-β)*G w)) (exp (β*x+(1-β)*y)) := by
  let z := β*x+(1-β)*y
  have h1 := hb.1
  have h2 := sub_nonneg.mpr hb.2
  have hf' : Measurable (pay χ j F) := by
    simp_rw [show pay χ j F = _ from funext (pay_eq χ j F)]
    exact Measurable.ite (measurableSet_eq_fun measurable_const hm) hf.exp measurable_const
  have hp := h.mul (mul_nonneg h1 (exp_pos (z-x)).le)
  have hq := k.mul (mul_nonneg h2 (exp_pos (z-y)).le)
  apply (hp.add hq (by positivity) (by positivity) (measurable_const.mul hf')).mono
  · intro w
    simp only [pay_eq]
    split
    · rw [mul_assoc,mul_assoc (1-β),← exp_add,← exp_add]
      have he : β*F w+(1-β)*G w = β*(z-x+F w)+(1-β)*(z-y+G w) := by unfold z; ring
      rw [he]
      exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) h1 h2 (by ring)
    · simp
  · rw [mul_assoc,mul_assoc (1-β),← exp_add,← exp_add,sub_add_cancel,sub_add_cancel]
    change β*exp z+(1-β)*exp z ≤ exp z
    exact le_of_eq (by ring)

omit [MeasurableSpace M] in
lemma Points.grow_exp (p : Points M) (f : M → ℝ) :
    p.grow (fun i => exp (f i)-1) = exp (p.total f) := by
  simp [grow,total,Real.exp_sum]

lemma Window.Prices.exp_test {B : Window Ω M} {a : Model Ω M} {j : Bool} {t l : ℝ}
    (hp : B.Prices μ a j t) {g : M → ℝ} (hm : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hg : Integrable (fun x => exp (a.B j t x) * (exp (g x)-1)) B.intensity)
    (hl : a.cost (.deleted j t) ≤ exp l) :
    Bound μ (pay a.colour j (fun w => a.score (.deleted j t) w + (B.points w).total g))
      (exp (l+B.weigh (a.B j t) (fun x => exp (g x)-1))) := by
  have ht := hp.full (g := fun x => exp (g x)-1) (hm.exp.sub measurable_const)
    (fun x => sub_nonneg.mpr (one_le_exp_iff.mpr (hn x))) hg
  apply ht.mono
  · intro w
    rw [pay_eq,Points.grow_exp]
    unfold branch payoff
    simp only [reduceCtorEq,Option.some.injEq,false_or,Real.exp_add]
    split <;> simp
  rw [exp_add]
  exact mul_le_mul_of_nonneg_right hl (exp_pos _).le

end Subthree.Poisson

