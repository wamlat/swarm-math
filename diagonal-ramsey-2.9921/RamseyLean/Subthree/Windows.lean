import Subthree.Points

/-! A finite mark window. The restriction of the intensity need only
be sigma-finite for the integral identities. All tests in a window
are against the original sample and its original edge colour. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real Finset Filter MeasureTheory
open scoped ENNReal

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]

structure Window (Ω M : Type) [MeasurableSpace Ω] [MeasurableSpace M] where
  intensity : Measure M
  [sigma : SigmaFinite intensity]
  points : Ω → Points M
  samples : ∀ f : M → ℝ, Measurable f → Measurable (fun w => (points w).total f)
  meas : ∀ k (H : (Fin k → M) → ℝ≥0∞), Measurable H →
    Measurable (fun w => (((points w).tuples k).map H).sum)

attribute [instance] Window.sigma

def Bound (μ : Measure Ω) (F : Ω → ℝ) (a : ℝ) : Prop :=
  (∫⁻ w, ENNReal.ofReal (F w) ∂μ) ≤ ENNReal.ofReal a

def branch (a : Model Ω M) (j : Bool) (t : ℝ) (w : Ω) :=
  payoff (some j) (a.colour w) (a.score (.deleted j t) w)

lemma hit_meas (a : Model Ω M) (j : Bool) (f : Ω → ℝ) (hm : Measurable f) :
    Measurable (fun w => payoff (some j) (a.colour w) (f w)) := by
  simp only [payoff,Option.some.injEq,reduceCtorEq,false_or]
  exact Measurable.ite (measurableSet_eq_fun measurable_const a.colourMeas)
    hm.exp measurable_const

lemma payoff_nn (j : Bool) (χ : Bool) (x : ℝ) : 0 ≤ payoff (some j) χ x := by
  unfold payoff; split; exact (exp_pos _).le; exact le_rfl

lemma branch_meas (a : Model Ω M) (j : Bool) (t : ℝ) : Measurable (branch a j t) :=
  hit_meas _ _ _ (a.score_meas _)

namespace Window
variable (B : Window Ω M) (μ : Measure Ω) (a : Model Ω M) (j : Bool) (t : ℝ)

def Prices : Prop :=
  ∀ k, PriceOn (a.ordered j t k) a.colour μ (fun w => (B.points w).tuples k)
    (Measure.pi fun _ : Fin k => B.intensity)

def weigh (b f : M → ℝ) := ∫ x, exp (b x) * f x ∂B.intensity

lemma price_of_perm {w : ∀ k : ℕ, Ω → List (Fin k → M)}
    (hp : ∀ k, PriceOn (a.ordered j t k) a.colour μ (w k)
      (Measure.pi fun _ : Fin k => B.intensity))
    (he : ∀ k x, (w k x).Perm ((B.points x).tuples k)) : B.Prices μ a j t := by
  intro k H hH
  have hh (x : Ω) :
      Tally (fun w => (B.points w).tuples k) H x = Tally (w k) H x := by
    rw [Tally.sum,Tally.sum]; exact ((he k x).map H).sum_eq.symm
  simp_rw [hh]
  exact hp k H hH

variable {f g b : M → ℝ} {c : ℝ}

lemma integrate (k : ℕ) (h : Increase f g c)
    (hf : Integrable (fun x => exp (b x) * f x) B.intensity)
    (hg : Integrable (fun x => exp (b x) * g x) B.intensity) :
    (∫⁻ x : Fin k → M, ENNReal.ofReal (exp (∑ i, b (x i))) *
      ENNReal.ofReal (diff f g c x) ∂Measure.pi (fun _ => B.intensity)) =
    ENNReal.ofReal ((B.weigh b g)^k - c * (B.weigh b f)^k) := by
  let P := Measure.pi (fun _ : Fin k => B.intensity)
  let v := fun (q : M → ℝ) (x : Fin k → M) => ∏ i, exp (b (x i)) * q (x i)
  have hv (q : M → ℝ) (ht : Integrable (fun x => exp (b x) * q x) B.intensity) :
      Integrable (v q) P :=
    Integrable.fintype_prod (μ := fun _ => B.intensity)
      (f := fun (_ : Fin k) x => exp (b x) * q x) (fun _ => ht)
  have e (q : M → ℝ) : ∫ x, v q x ∂P = B.weigh b q ^ k := by
    have he := integral_fin_nat_prod_eq_prod (E := fun _ : Fin k => M)
      (fun (_ : Fin k) x => exp (b x) * q x) (μ := fun _ => B.intensity)
    simpa only [v,P,weigh,prod_const,card_univ,Fintype.card_fin] using he
  have eq (x : Fin k → M) :
      exp (∑ i, b (x i)) * diff f g c x = v g x - c * v f x := by
    simp only [v,diff,term,Real.exp_sum,prod_mul_distrib]
    ring
  have hn : 0 ≤ᵐ[P] fun x => v g x - c * v f x := by
    apply Eventually.of_forall
    intro x
    change 0 ≤ v g x - c * v f x
    rw [← eq]; exact mul_nonneg (exp_pos _).le (h.positive x)
  rw [← e,← e,← integral_const_mul,← integral_sub (hv g hg) ((hv f hf).const_mul c),
    ofReal_integral_eq_lintegral_ofReal (f := fun x => v g x - c * v f x) ((hv g hg).sub ((hv f hf).const_mul c)) hn]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_mul (exp_pos _).le,eq]

lemma measurable_diff (k : ℕ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x : Fin k → M => ENNReal.ofReal (diff f g c x)) := by
  have ev (q : M → ℝ) (hq : Measurable q) : Measurable (term (k := k) q) :=
    Finset.measurable_prod _ fun i _ => hq.comp (measurable_pi_apply i)
  exact ((ev g hg).sub (measurable_const.mul (ev f hf))).ennreal_ofReal

end Window
end Subthree.Poisson

