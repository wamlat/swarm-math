import Subthree.LogInterpolation

/-! What remains to be proved about the regular entropy cost.
Each request names a density threshold, one test parameter and an
upper bound. The quadratic scaling property gives all smaller tests. -/
namespace Subthree.Numeric
open Real Poisson Ramsey

open Marginal

abbrev Cost := ℝ → ℝ → ℝ

def Scales (F : Cost) :=
  ∀ d, 0 < d → d ≤ 1 → ∀ t, 0 < t → t < 1 →
    ∀ r, 0 ≤ r → r ≤ t → F d r ≤ F d t / t^2*r^2

def Request (F : Cost) (p t k : Q) : Prop :=
  ∀ d, p.v ≤ d → d ≤ 1 → F d t.v ≤ k.v

def smallTest := scaled 12 100
def Near (F : Cost) (p k : Q) := Request F p smallTest (k*smallTest*smallTest)

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {a : Model Ω M} {j : Bool} {W : ℝ}

variable {F : Cost} {x : Site} {d : ℝ} {t k : Q} {u : ℝ}

lemma Request.fee (h : Request F x.p t k) (hs : Scales F)
    (hx : Within a j x) (hd : x.p.v ≤ d) (hu : d ≤ 1) (hk : a.K j = F d)
    (ht : 0 < t.v) (ht' : t.v < 1) (hb : 2*x.μ.v*k.v ≤ u*t.v^2) :
    Fee a j u := by
  have ht2 : 0 < t.v^2 := by positivity
  refine ⟨x.μ.v*k.v/t.v^2,⟨div_nonneg (mul_nonneg x.μ.nn k.nn) ht2.le,t.v,ht,?_⟩,?_⟩
  · intro r hr
    have hp := (rational_range r).1
    have h₁ := hs d (hx.p.trans_le hd) hu _ ht ht' _ hp hr
    rw [hk]
    have h₂ := (mul_le_mul_of_nonneg_left h₁ hx.μn).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (h d hd hu) ht2.le) (sq_nonneg _)) hx.μn)
    exact h₂.trans ((mul_le_mul_of_nonneg_right hx.weight
      (mul_nonneg (div_nonneg k.nn ht2.le) (sq_nonneg _))).trans_eq (by ring))
  · rw [← mul_div_assoc,div_le_iff₀ ht2]
    linarith only [hb]

lemma Near.fee (h : Near F x.p k) (hs : Scales F)
    (hx : Within a j x) (hd : x.p.v ≤ d) (hu : d ≤ 1) (hk : a.K j = F d)
    (hb : (num 2*x.μ*k).le (num 5) = true) : Fee a j 5 := by
  have he := Q.le_iff.mp hb
  simp only [Q.mul,Q.num_v,Nat.cast_ofNat] at he
  apply Request.fee h hs hx hd hu hk (by norm_num [smallTest,scaled_eq])
    (by norm_num [smallTest,scaled_eq])
  rw [Q.mul,Q.mul]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg smallTest.v)]

def Joint.needs (z : Joint) (s : Grid.Span) (F : Cost) : Prop :=
  Near F (z.left s).p (readQ z.red 4) ∧ Near F (z.right s).p (readQ z.blue 4) ∧
  ∀ i j, let r := (z.tests.pick i j).duo j
         Request F (z.right s).p r.x.b.r r.x.K ∧ Request F (z.left s).p r.y.b.r r.y.K

end Subthree.Numeric
