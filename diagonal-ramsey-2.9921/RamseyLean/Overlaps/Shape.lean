module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith

/-! An elementary form of the two-tangency test. The positive factors let us
change coordinates and multiply the last derivative by a positive weight. -/

@[expose] public section

namespace Overlaps
open Set

/-- The derivative of f is g times a strictly positive, possibly variable factor. -/
def ScaledDeriv (f g : ℝ → ℝ) : Prop :=
  ∀ x, ∃ p : ℝ, 0 < p ∧ HasDerivAt f (p * g x) x

variable {F f g h : ℝ → ℝ} {a b : ℝ}

lemma ScaledDeriv.sample (hf : ScaledDeriv f g) (hab : a < b) :
    ∃ c ∈ Ioo a b, (f a ≤ f b → 0 ≤ g c) ∧ (f b ≤ f a → g c ≤ 0) := by
  have hd : Differentiable ℝ f := fun x => by
    obtain ⟨_, _, h'⟩ := hf x
    exact h'.differentiableAt
  obtain ⟨c, hc, hv⟩ := exists_deriv_eq_slope f hab hd.continuous.continuousOn hd.differentiableOn
  obtain ⟨p, hp, he⟩ := hf c
  rw [he.deriv] at hv
  refine ⟨c, hc, ?_, ?_⟩
  · intro H
    apply nonneg_of_mul_nonneg_right _ hp
    rw [hv]
    exact div_nonneg (sub_nonneg.mpr H) (sub_nonneg.mpr hab.le)
  · intro H
    apply nonpos_of_mul_nonpos_right _ hp
    rw [hv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr H) (sub_nonneg.mpr hab.le)

/-- Three consecutive slopes of signs -, +, - force a non-increasing pair in h. -/
private lemma no_zigzag (hf : ScaledDeriv f g) (hg : ScaledDeriv g h) (hh : StrictMono h)
    {u v w z : ℝ} (hu : u < v) (hv : v < w) (hw : w < z)
    (A : f v ≤ f u) (B : f v ≤ f w) (C : f z ≤ f w) : False := by
  obtain ⟨p, hp, _, ha⟩ := hf.sample hu
  obtain ⟨q, hq, hb, _⟩ := hf.sample hv
  obtain ⟨r, hr, _, hc⟩ := hf.sample hw
  obtain ⟨x, hx, hx', _⟩ := hg.sample (hp.2.trans hq.1)
  obtain ⟨y, hy, _, hy'⟩ := hg.sample (hq.2.trans hr.1)
  exact (hh (hx.2.trans hy.1)).not_ge
    ((hy' ((hc C).trans (hb B))).trans (hx' ((ha A).trans (hb B))))

/-- A function with two horizontal tangencies at height zero is everywhere
nonnegative if its scaled third derivative is strictly increasing. -/
theorem two_tangencies (hF : ScaledDeriv F f) (hf : ScaledDeriv f g)
    (hg : ScaledDeriv g h) (hh : StrictMono h) (hab : a < b)
    (A : F a = 0) (B : F b = 0) (A' : f a = 0) (B' : f b = 0) (z : ℝ) :
    0 ≤ F z := by
  by_contra! hz
  obtain ⟨c, hc, hc₁, hc₂⟩ := hF.sample hab
  have H : f c = 0 := le_antisymm (hc₂ (by linarith)) (hc₁ (by linarith))
  rcases lt_trichotomy z a with hza | hza | haz
  · obtain ⟨p, hp, he, _⟩ := hF.sample hza
    exact no_zigzag hf hg hh hp.2 hc.1 hc.2
      (A'.le.trans (he (by linarith))) (by linarith) (by linarith)
  · exact hz.ne (hza ▸ A)
  rcases lt_trichotomy z b with hzb | hzb | hbz
  · obtain ⟨p, hp, _, he⟩ := hF.sample haz
    obtain ⟨q, hq, he', _⟩ := hF.sample hzb
    have P := he (by linarith)
    have Q := he' (by linarith)
    exact no_zigzag hf hg hh hp.1 (hp.2.trans hq.1) hq.2
      (by linarith) (P.trans Q) (by linarith)
  · exact hz.ne (hzb ▸ B)
  · obtain ⟨p, hp, _, he⟩ := hF.sample hbz
    exact no_zigzag hf hg hh hc.1 hc.2 hp.1
      (by linarith) (by linarith) ((he (by linarith)).trans B'.ge)

end Overlaps
