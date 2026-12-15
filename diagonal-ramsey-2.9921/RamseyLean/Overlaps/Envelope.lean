module

public import Overlaps.Shape
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The lower envelope in the two-overlap inequality.
We parametrize the minimizer by r = exp u. This avoids differentiating an inverse. -/

@[expose] public section

noncomputable section
open Real
namespace Overlaps.Envelope

variable (p a g d s h : ℝ)

/-- For each z the minimizing r satisfies p exp(a + gz - r) = 2r.
Writing r = exp u gives the following explicit parametrization of z. -/
def Z (u : ℝ) := (u + exp u - log (p/2) - a) / g

def W (u : ℝ) :=
  (exp u)^2 + 2 * exp u - d^2 * (Z p a g u)^2 -
  p * exp (-(s * Z p a g u)) * (h + Z p a g u)

def W₁ (u : ℝ) :=
  2*g * exp u - 2*d^2 * Z p a g u -
  p * exp (-(s * Z p a g u)) * (1 - s * (h + Z p a g u))

def W₂ (u : ℝ) :=
  2*g^2 * (exp u / (1 + exp u)) - 2*d^2 +
  p*s * exp (-(s * Z p a g u)) * (2 - s * (h + Z p a g u))

/-- The third derivative in z, multiplied by exp(sz). -/
def H (u : ℝ) :=
  2*g^3 * (exp (s * Z p a g u) * exp u / (1 + exp u)^3) -
  p*s^2 * (3 - s * (h + Z p a g u))

lemma Z_deriv (u : ℝ) : HasDerivAt (Z p a g) ((1 + exp u) / g) u :=
  ((((hasDerivAt_id' u).fun_add (Real.hasDerivAt_exp u)).sub_const (log (p/2))).sub_const a).div_const g

lemma scaled_zero (hg : 0 < g) :
    ScaledDeriv (W p a g d s h) (W₁ p a g d s h) := by
  intro u
  refine ⟨(1 + exp u)/g, by positivity, ?_⟩
  have R := Real.hasDerivAt_exp u
  have D := Z_deriv p a g u
  have E := ((D.const_mul s).fun_neg).exp
  have q := (((R.fun_pow 2).fun_add (R.const_mul 2)).fun_sub
    ((D.fun_pow 2).const_mul (d^2))).fun_sub ((E.const_mul p).fun_mul (D.const_add h))
  apply q.congr_deriv
  unfold W₁
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

lemma scaled_one (hg : 0 < g) :
    ScaledDeriv (W₁ p a g d s h) (W₂ p a g d s h) := by
  intro u
  refine ⟨(1 + exp u)/g, by positivity, ?_⟩
  have R := Real.hasDerivAt_exp u
  have D := Z_deriv p a g u
  have E := ((D.const_mul s).fun_neg).exp
  have q := ((R.const_mul (2*g)).fun_sub (D.const_mul (2*d^2))).fun_sub
    ((E.const_mul p).fun_mul (((D.const_add h).const_mul s).const_sub 1))
  apply q.congr_deriv
  unfold W₂
  have hr : 0 < 1 + exp u := by positivity
  field_simp
  ring

lemma scaled_two (hg : 0 < g) :
    ScaledDeriv (W₂ p a g d s h) (H p a g s h) := by
  intro u
  refine ⟨(1 + exp u)/g * exp (-(s * Z p a g u)), by positivity, ?_⟩
  have R := Real.hasDerivAt_exp u
  have D := Z_deriv p a g u
  have E := ((D.const_mul s).fun_neg).exp
  have hr : 0 < 1 + exp u := by positivity
  have q := (((R.fun_div (R.const_add 1) hr.ne').const_mul (2*g^2)).sub_const (2*d^2)).fun_add
    ((E.const_mul (p*s)).fun_mul (((D.const_add h).const_mul s).const_sub 2))
  apply q.congr_deriv
  unfold H
  simp only [Real.exp_neg]
  field_simp
  ring

lemma H_strict (hp : 0 < p) (hg : 0 < g) (hs : 0 < s) (hsg : g < 3*s) :
    StrictMono (H p a g s h) := by
  apply strictMono_of_deriv_pos
  intro u
  have R := Real.hasDerivAt_exp u
  have D := Z_deriv p a g u
  have E := (D.const_mul s).exp
  have hr : 0 < 1 + exp u := by positivity
  have q := (((E.fun_mul R).fun_div ((R.const_add 1).fun_pow 3)
    (pow_ne_zero 3 hr.ne')).const_mul (2*g^3)).fun_sub
    ((((D.const_add h).const_mul s).const_sub 3).const_mul (p*s^2))
  have poly : 0 < s*(1+exp u)^2 + g*(1-2*exp u) := by
    have aux := mul_pos (sub_pos.mpr hsg) (pow_pos hr 2)
    nlinarith [mul_nonneg hg.le (sq_nonneg (exp u - 2))]
  have q' : HasDerivAt (H p a g s h)
      (2*g^2 * exp (s * Z p a g u) * exp u / (1+exp u)^4 *
       (s*(1+exp u)^2 + g*(1-2*exp u)) + p*s^3 * ((1 + exp u)/g)) u := by
    apply q.congr_deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    field_simp
    ring
  rw [q'.deriv]
  exact add_pos (mul_pos (by positivity) poly) (by positivity)


lemma Z_surjective (hg : 0 < g) : Function.Surjective (Z p a g) := by
  intro y
  let q := y*g + log (p/2) + a
  have hc : Continuous (Z p a g) := continuous_iff_continuousAt.mpr fun u => (Z_deriv p a g u).continuousAt
  apply intermediate_value_univ (min 0 (q-1)) q hc
  constructor
  · have he : exp (min 0 (q-1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (min_le_left ..)
    apply (div_le_iff₀ hg).mpr
    have ht := min_le_right (0 : ℝ) (q-1)
    change min 0 (q-1) + exp (min 0 (q-1)) - log (p/2) - a ≤ y*g
    unfold q at *
    linarith
  · apply (le_div_iff₀ hg).mpr
    change y*g ≤ q + exp q - log (p/2) - a
    have he := exp_pos q
    unfold q at *
    linarith

lemma Z_eq_iff (hp : 0 < p) (hg : 0 < g) (u z : ℝ) :
    Z p a g u = z ↔ p * exp (a + g*z - exp u) = 2*exp u := by
  have hi : 0 < p * exp (a + g*z - exp u) := by positivity
  have hj : 0 < 2 * exp u := by positivity
  have hjj : p * exp (a + g*z - exp u) = 2*exp u ↔ log (p * exp (a + g*z - exp u)) = log (2*exp u) := by
    constructor
    · exact congrArg Real.log
    · intro hx
      simpa only [Real.exp_log hi, Real.exp_log hj] using congrArg Real.exp hx
  rw [hjj]
  unfold Z
  rw [div_eq_iff hg.ne', Real.log_div hp.ne' (by norm_num),
    Real.log_mul hp.ne' (exp_pos _).ne', Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  constructor <;> intro hx <;> linarith

/-- The exponential tangent inequality plus a square proves minimality
without any first-order optimality assumption. -/
lemma minimum_at (hp : 0 < p) (hg : 0 < g) {u z : ℝ} (hu : Z p a g u = z) (v : ℝ) :
    (exp u)^2 + 2*exp u ≤ p * exp (a + g*z - v) + v^2 := by
  have he := (Z_eq_iff p a g hp hg u z).mp hu
  rw [show a+g*z-v = (a+g*z-exp u)+(exp u-v) by ring, exp_add, ← mul_assoc, he]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (exp u-v))
    (show 0 ≤ 2*exp u by positivity), sq_nonneg (exp u-v)]

/-- At two prescribed points on the envelope it suffices to check the
value and first derivative. The conclusion holds for arbitrary z,v. -/
theorem lower_bound (hp : 0 < p) (hg : 0 < g) (hs : 0 < s) (hsg : g < 3*s)
    {u₀ u₁ : ℝ} (hu : u₀ < u₁)
    (A : W p a g d s h u₀ = 0) (B : W p a g d s h u₁ = 0)
    (A' : W₁ p a g d s h u₀ = 0) (B' : W₁ p a g d s h u₁ = 0) (z v : ℝ) :
    d^2*z^2 + p*exp (-(s*z))*(h+z) ≤ p * exp (a+g*z-v) + v^2 := by
  obtain ⟨u, hz⟩ := Z_surjective p a g hg z
  have hW := two_tangencies (scaled_zero p a g d s h hg)
    (scaled_one p a g d s h hg) (scaled_two p a g d s h hg)
    (H_strict p a g s h hp hg hs hsg) hu A B A' B' u
  unfold W at hW
  rw [hz] at hW
  exact le_trans (by linarith only [hW]) (minimum_at p a g hp hg hz v)

end Overlaps.Envelope
