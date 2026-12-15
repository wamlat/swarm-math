import Subthree.SplitTest

/-! Deterministic data for one of the two branches in Section 54.
The functions depend on the mark. None of them observes the colour,
the regular variables or the realization of the point process. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real Finset Filter MeasureTheory
open scoped ENNReal

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]

def regular (a : Model Ω M) (j : Bool) (t : ℝ) (w : Ω) :=
  a.regular j w + t * a.regular (!j) w

def norm (D : M → ℝ) (x : M) := exp (D x)-1
def mass (D : M → ℝ) (x : M) := norm D x-D x

def compensator (B : Window Ω M) (D : M → ℝ) := ∫ x, norm D x ∂B.intensity
def moment (B : Window Ω M) (D : M → ℝ) := ∫ x, mass D x ∂B.intensity

def error (B : Window Ω M) (a : Model Ω M) (j : Bool) (w : Ω) :=
  a.residual j w - ((B.points w).total (a.jump j) - ∫ x, a.jump j x ∂B.intensity)
def penalty (B : Window Ω M) (a : Model Ω M) (w : Ω) :=
  |error B a true w| + |error B a false w|

def logWeight (B : Window Ω M) (a : Model Ω M) (D : M → ℝ) (w : Ω) :=
  (B.points w).total D - compensator B D - penalty B a w

def target (B : Window Ω M) (a : Model Ω M) (D : M → ℝ) (j : Bool) (t W : ℝ) (w : Ω) :=
  W * pay a.colour j (fun x => regular a j t x + logWeight B a D x) w

structure Route (a : Model Ω M) (D : M → ℝ) (j : Bool) (t W P : ℝ) where
  v : Ratio
  r : Ratio
  β : ℝ
  hb : β ∈ Set.Icc (0:ℝ) 1
  mix : t = β*(v.val:ℝ)+(1-β)*(r.val:ℝ)
  L : ℝ
  N : ℝ
  first : a.cost (.deleted j v.val) ≤ exp L
  second : a.cost (.mixed j r.val) ≤ exp N
  hw : 0 < W
  hp : W*exp (β*L+(1-β)*N) ≤ P
  C : ℝ
  hc : 0 ≤ C
  G : M → ℝ
  A : M → ℝ
  U : M → ℝ
  gm : Measurable G
  am : Measurable A
  um : Measurable U
  gn : ∀ x, 0 ≤ G x
  an : ∀ x, 0 ≤ A x
  un : ∀ x, 0 ≤ U x
  base : ∀ x, exp ((β*(a.B j v.val x+G x)+(1-β)*a.jump j x) - a.B j t x) ≤ 1+A x
  cover : ∀ x, exp (D x-a.B j t x) ≤
    exp ((β*(a.B j v.val x+G x)+(1-β)*a.jump j x) - a.B j t x) + U x

namespace Route
variable {a : Model Ω M} {D : M → ℝ} {j : Bool} {t W P : ℝ} (s : Route a D j t W P)

def H (x : M) := s.β*(a.B j s.v.val x+s.G x)+(1-s.β)*a.jump j x
def firstGain (x : M) := exp (a.B j s.v.val x) * (exp (s.G x)-1)
def baseGain (x : M) := exp (a.B j t x) * s.A x
def extra (x : M) := exp (a.B j t x) * s.U x
def primary (x : M) := s.β*(a.B j s.v.val x + s.firstGain x)+(1-s.β)*a.jump j x - norm D x
def reserve (x : M) := a.B j t x + s.baseGain x - norm D x
def exponent (x : M) := s.primary x + (1+s.C)*s.extra x

structure Finite (B : Window Ω M) : Prop where
  jump : ∀ k, Integrable (a.jump k) B.intensity
  norm : Integrable (Poisson.norm D) B.intensity
  gain : Integrable s.firstGain B.intensity
  base : Integrable s.baseGain B.intensity
  extra : Integrable s.extra B.intensity

include s in
lemma nonneg : 0 ≤ P :=
  (mul_pos s.hw (exp_pos _)).le.trans s.hp

lemma prod (p : Points M) :
    exp (p.total D) ≤ exp (p.total s.H) +
    exp (p.total (a.B j t)) * (p.grow (fun x => s.A x+s.U x)-p.grow s.A) :=
  split_shift p s.un s.base s.cover

lemma ex_nonneg (x : M) : 0 ≤ s.extra x := mul_nonneg (exp_pos _).le (s.un x)

variable {s} {B : Window Ω M}

lemma Finite.affine (h : s.Finite B) (z : ℝ) :
    Integrable (a.B j z) B.intensity :=
  (h.jump j).add ((h.jump (!j)).const_mul z)

lemma Finite.added (h : s.Finite B) :
    Integrable (fun x => exp (a.B j t x) * (s.A x+s.U x)) B.intensity := by
  simp only [mul_add]
  exact h.base.add h.extra

lemma Finite.prime (h : s.Finite B) : Integrable s.primary B.intensity :=
  ((((h.affine s.v.val).add h.gain).const_mul s.β).add
    ((h.jump j).const_mul (1-s.β))).sub h.norm

lemma Finite.other (h : s.Finite B) : Integrable s.reserve B.intensity :=
  ((h.affine t).add h.base).sub h.norm

lemma Finite.net (h : s.Finite B) : Integrable s.exponent B.intensity :=
  h.prime.add (h.extra.const_mul _)

end Route
end Subthree.Poisson

