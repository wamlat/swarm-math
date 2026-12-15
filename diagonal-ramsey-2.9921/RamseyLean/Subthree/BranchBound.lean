import Subthree.Compensation

/-! The finite-window version of the insertion and interpolation
argument. The only numerical side condition is a comparison of costs,
which are integrals over the mark space, with no colour indicator. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real MeasureTheory

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {B : Window Ω M} {a : Model Ω M} {j : Bool}
  {D : M → ℝ} {t W P : ℝ} {s : Route a D j t W P}

def Available (μ : Measure Ω) (B : Window Ω M) (a : Model Ω M) (j : Bool) :=
  ∀ t : Ratio, B.Prices μ a j t.val ∧ a.Ordinary μ (.mixed j t.val)

lemma rational_range (t : Ratio) : (t.val:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by exact_mod_cast t.property.1,by exact_mod_cast t.property.2.le⟩

namespace Route

def Affordable (s : Route a D j t W P) (B : Window Ω M) : Prop :=
  W*a.cost (.deleted j t)*exp (∫ x, s.reserve x ∂B.intensity) ≤
    P*exp (∫ x, s.primary x ∂B.intensity)*(1+s.C)

lemma allowance (h : s.Finite B) {E : M → ℝ} (hi : Integrable E B.intensity)
    (he : ∀ x, s.reserve x ≤ s.primary x + E x)
    (hp : W * a.cost (.deleted j t) * exp (∫ x, E x ∂B.intensity) ≤ P*(1+s.C)) :
    s.Affordable B := by
  have hh := integral_mono h.other (h.prime.add hi) he
  rw [integral_add' h.prime hi] at hh
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh)
    (mul_nonneg s.hw.le (a.cost_nonneg _))).trans
  rw [exp_add]
  linarith only [mul_le_mul_of_nonneg_right hp (exp_pos (∫ x, s.primary x ∂B.intensity)).le]

lemma joint (h : s.Finite B) (hb : s.Affordable B)
    (hv : B.Prices μ a j s.v.val) (hr : a.Ordinary μ (.mixed j s.r.val))
    (hp : B.Prices μ a j t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Bound μ (target B a D j t W) (P*exp (∫ x, s.exponent x ∂B.intensity)) := by
  have hz : 0 ≤ ∫ x, s.extra x ∂B.intensity := integral_nonneg s.ex_nonneg
  have hn := mul_nonneg (mul_nonneg (mul_nonneg s.hw.le (a.cost_nonneg (.deleted j t)))
    (exp_pos (∫ x, s.reserve x ∂B.intensity)).le) (sub_nonneg.mpr (one_le_exp_iff.mpr hz))
  apply ((main_bound h hv hr).add (other_bound h hp)
    (mul_nonneg s.nonneg (exp_pos _).le) hn (s.main_meas B)).mono (s.point h ht)
  unfold exponent
  rw [integral_add h.prime (h.extra.const_mul _),integral_const_mul]
  exact combine s.nonneg s.hc hz hb

lemma price {t : Ratio} {s : Route a D j t.val W P}
    (h : s.Finite B) (hb : s.Affordable B) (ha : Available μ B a j) :
    Bound μ (target B a D j t.val W) (P*exp (∫ x, s.exponent x ∂B.intensity)) :=
  joint h hb (ha s.v).1 (ha s.r).2 (ha t).1 (rational_range t)

end Route
end Subthree.Poisson

