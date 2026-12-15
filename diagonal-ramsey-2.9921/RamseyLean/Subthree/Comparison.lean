import Subthree.Association
import Subthree.Interpolation

/-! Common-colour comparison. The estimates under changed Poisson
intensity, and the independent-marginal lower bound, are separate inputs.
All expectations in the comparison can be nonnegative extended integrals. -/
noncomputable section
namespace Subthree.Compare
open Real MeasureTheory
open scoped ENNReal
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]

def pair (a : Ramsey.Model Ω M) (w : Ω) : Plane := (a.regular true w,a.regular false w)
lemma pair_meas (a : Ramsey.Model Ω M) : Measurable (pair a) :=
  (a.regMeas true).prodMk (a.regMeas false)

namespace Test
variable (T : Test) (a : Ramsey.Model Ω M)

def first (w : Ω) := if a.colour w = true then ENNReal.ofReal (T.red (pair a w)) else 0
def second (w : Ω) := if a.colour w = false then ENNReal.ofReal (T.blue (pair a w)) else 0

lemma selected (q : Measure Ω) :
    (∫⁻ z, T.score z ∂q.map (pair a)) ≤
      (∫⁻ w, T.first a w ∂q) + ∫⁻ w, T.second a w ∂q := by
  have hf : Measurable (T.first a) := by
    apply Measurable.ite (a.colourMeas (measurableSet_singleton true)) _ measurable_const
    exact (measurable_const.mul ((a.regMeas true).add
      (measurable_const.mul (a.regMeas false))).exp).ennreal_ofReal
  rw [lintegral_map T.measurable (pair_meas a),← lintegral_add_left hf]
  apply lintegral_mono
  intro w
  cases hw : a.colour w
  · simpa only [score,first,second,hw,Bool.false_eq_true,↓reduceIte,zero_add]
      using ENNReal.ofReal_mono (min_le_right (T.red (pair a w)) (T.blue (pair a w)))
  · simpa only [score,first,second,hw,Bool.true_eq_false,↓reduceIte,add_zero]
      using ENNReal.ofReal_mono (min_le_left (T.red (pair a w)) (T.blue (pair a w)))

end Test

/-- A pair of branch estimates, in the notation of (54.5). -/
structure Budget extends Test where
  P : ℝ
  Q : ℝ
  hP : 0 ≤ P
  hQ : 0 ≤ Q
  m : ℝ
  hm : 0 < m
  p : ℝ
  q : ℝ
  fullP : ℝ
  fullQ : ℝ
  hP' : 0 ≤ fullP
  hQ' : 0 ≤ fullQ
  Δ : ℝ
  oneColumn : Bool

namespace Budget
variable (B : Budget) (a : Ramsey.Model Ω M) (ρ : Measure Ω)

def Pass : Prop :=
  if B.oneColumn then
    B.P*exp (-B.m) + B.Q*max (exp B.Δ) (exp (B.m*B.q)) ≤ B.P+B.Q
  else
    B.fullP*exp (-B.m)+B.fullQ ≤ B.P+B.Q ∧
    B.fullP+B.fullQ*exp (-B.m) ≤ B.P+B.Q ∧
    B.P*exp (B.m*B.p)+B.Q*exp (-B.m) ≤ B.P+B.Q ∧
    B.P*exp (-B.m)+B.Q*exp (B.m*B.q) ≤ B.P+B.Q

def Lower : Prop :=
  ENNReal.ofReal (B.P+B.Q) < ∫⁻ z, B.score z ∂independent (ρ.map (pair a))

def Branches (x y : ℝ) : Prop :=
  ∃ ν : Measure Ω, ν.map (pair a) = ρ.map (pair a) ∧
    (∫⁻ w, B.first a w ∂ν) ≤ ENNReal.ofReal x ∧
    (∫⁻ w, B.second a w ∂ν) ≤ ENNReal.ofReal y

/-- The three alternatives are the one-column, large-mass and small-mass
estimates *before* the last scalar convexity step. -/
def Tilt : Prop :=
  if B.oneColumn then
    ∃ u : ℝ, 0 ≤ u ∧ B.Branches a ρ (B.P*exp (-u))
      (B.Q*(if B.m ≤ u then exp B.Δ else exp (u*B.q)))
  else
    (∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ B.m ≤ x+y ∧
      B.Branches a ρ (B.fullP*exp (-x)) (B.fullQ*exp (-y))) ∨
    (∃ u A : ℝ, 0 ≤ u ∧ u ≤ A ∧ A ≤ B.m ∧
      B.Branches a ρ (B.P*exp (u*B.p-(A-u))) (B.Q*exp ((A-u)*B.q-u)))

lemma bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : B.Branches a ρ x y)
    (hs : x+y ≤ B.P+B.Q) :
    (∫⁻ z, B.score z ∂ρ.map (pair a)) ≤ ENNReal.ofReal (B.P+B.Q) := by
  obtain ⟨ν,he,hx',hy'⟩ := h
  rw [← he]
  apply (B.selected a ν).trans
  apply (add_le_add hx' hy').trans
  rw [← ENNReal.ofReal_add hx hy]
  exact ENNReal.ofReal_mono hs

theorem upper (hc : B.Pass) (ht : B.Tilt a ρ) :
    (∫⁻ z, B.score z ∂ρ.map (pair a)) ≤ ENNReal.ofReal (B.P+B.Q) := by
  unfold Pass at hc
  unfold Tilt at ht
  split at hc <;> rename_i e <;> simp only [e,↓reduceIte] at ht
  · obtain ⟨u,hu,hh⟩ := ht
    exact B.bound a ρ (mul_nonneg B.hP (exp_pos _).le)
      (mul_nonneg B.hQ (by split <;> exact (exp_pos _).le)) hh (solo B.hP B.hQ hu hc)
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
    rcases ht with ⟨x,y,hx,hy,hxy,hh⟩|⟨u,A,hu,hu',hA,hh⟩
    · exact B.bound a ρ (mul_nonneg B.hP' (exp_pos _).le) (mul_nonneg B.hQ' (exp_pos _).le)
        hh (large B.hP' B.hQ' B.hm hx hy hxy h₁ h₂)
    · exact B.bound a ρ (mul_nonneg B.hP (exp_pos _).le) (mul_nonneg B.hQ (exp_pos _).le)
        hh (small B.hP B.hQ hu hu' hA le_rfl h₃ h₄)

theorem impossible [IsProbabilityMeasure ρ] (h : Associated (ρ.map (pair a)))
    (hc : B.Pass) (ht : B.Tilt a ρ) (hl : B.Lower a ρ) : False :=
  (not_lt_of_ge ((B.associated h).trans (B.upper a ρ hc ht))) hl

end Budget
end Subthree.Compare
