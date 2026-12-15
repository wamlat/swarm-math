import Subthree.Route

/-! Separate the regular mixed term and the nonnegative increment
in a finite window. Both estimates use the same colour event. -/
noncomputable section
namespace Subthree.Poisson.Route
open Ramsey Real Finset MeasureTheory

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {a : Model Ω M} {D : M → ℝ} {j : Bool} {t W P : ℝ}
  (s : Route a D j t W P) (B : Window Ω M)

def mainOffset :=
  s.β*(∫ x, a.B j s.v.val x ∂B.intensity) +
      (1-s.β)*(∫ x, a.jump j x ∂B.intensity) - compensator B D

def otherOffset (B : Window Ω M) (a : Model Ω M) (D : M → ℝ) (j : Bool) (t : ℝ) :=
  (∫ x, a.B j t x ∂B.intensity) - compensator B D

def middle (w : Ω) :=
  s.β*(a.score (.deleted j s.v.val) w + (B.points w).total s.G)
    +(1-s.β)*a.score (.mixed j s.r.val) w

def mainTerm (w : Ω) :=
  W * exp (s.mainOffset B) * pay a.colour j (s.middle B) w

def shift (w : Ω) :=
  (B.points w).grow (fun x => s.A x + s.U x) - (B.points w).grow s.A

def otherTerm (w : Ω) :=
  W * exp (otherOffset B a D j t) * (branch a j t w * s.shift B w)

lemma main_meas : Measurable (s.mainTerm B) := by
  have hm : Measurable (s.middle B) :=
    (measurable_const.mul ((a.score_meas _).add (B.samples _ s.gm))).add
      (measurable_const.mul (a.score_meas _))
  exact measurable_const.mul (hit_meas a _ _ hm)

lemma increase : Increase s.A (fun x => s.A x+s.U x) 1 :=
  ⟨s.an,fun i => le_add_of_nonneg_right (s.un i),zero_le_one,le_rfl⟩

lemma shift_nn (w : Ω) : 0 ≤ s.shift B w := by
  simpa only [one_mul,shift] using s.increase.inc (B.points w)

variable {B s} {μ : Measure Ω}

lemma main_bound (h : s.Finite B) (hp : B.Prices μ a j s.v.val)
    (hm : a.Ordinary μ (.mixed j s.r.val)) :
    Bound μ (s.mainTerm B) (P * exp (∫ x, s.primary x ∂B.intensity)) := by
  have h₁ := hp.exp_test s.gm s.gn h.gain s.first
  have h₂ : Bound μ (pay a.colour j (a.score (.mixed j s.r.val))) (exp s.N) :=
    le_trans hm (ENNReal.ofReal_mono s.second)
  have hh := pay_comb a.colourMeas s.hb ((a.score_meas _).add (B.samples _ s.gm)) h₁ h₂
  apply (hh.mul (mul_nonneg s.hw.le (exp_pos (s.mainOffset B)).le)).mono (fun _ => le_rfl)
  apply le_trans _ (mul_le_mul_of_nonneg_right s.hp (exp_pos _).le)
  apply le_of_eq
  rw [mul_assoc,mul_assoc W,← exp_add,← exp_add]
  congr 2
  unfold mainOffset primary compensator
  erw [integral_sub ((((h.affine s.v.val).add h.gain).const_mul s.β).add
    ((h.jump j).const_mul (1-s.β))) h.norm,
    integral_add (((h.affine s.v.val).add h.gain).const_mul s.β)
      ((h.jump j).const_mul (1-s.β)),integral_const_mul,integral_const_mul,
    integral_add (h.affine s.v.val) h.gain]
  unfold Window.weigh firstGain
  ring

lemma other_bound (h : s.Finite B) (hp : B.Prices μ a j t) :
    Bound μ (s.otherTerm B)
      (W*a.cost (.deleted j t)*exp (∫ x, s.reserve x ∂B.intensity)*
        (exp (∫ x, s.extra x ∂B.intensity)-1)) := by
  have hh := hp.generating s.increase s.am (s.am.add s.um) h.base h.added
  simp only [one_mul] at hh
  apply (hh.mul (mul_nonneg s.hw.le (exp_pos (otherOffset B a D j t)).le)).mono
    (fun _ => le_rfl)
  have he : B.weigh (a.B j t) (fun x => s.A x + s.U x) =
      B.weigh (a.B j t) s.A + ∫ x, s.extra x ∂B.intensity := by
    unfold Window.weigh
    simp only [mul_add]
    exact integral_add h.base h.extra
  have hv : (∫ x, s.reserve x ∂B.intensity) =
      otherOffset B a D j t + B.weigh (a.B j t) s.A := by
    unfold reserve otherOffset compensator
    erw [integral_sub ((h.affine t).add h.base) h.norm,integral_add (h.affine t) h.base]
    unfold Window.weigh baseGain
    ring
  rw [he,hv,exp_add,exp_add]
  exact le_of_eq (by ring)

end Subthree.Poisson.Route

