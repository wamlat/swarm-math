import Subthree.Regions

/-! The exponent and the cost of the second price, pointwise. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real MeasureTheory
open scoped Classical

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {B : Window Ω M} {a : Model Ω M} {μ : Measure Ω} {j : Bool}
  {t W P ρ m : ℝ} {D : M → ℝ} {S : Set M} {c : Coeff t}

namespace Region
variable (h : Region B a j c D S ρ) (r : Rates a j c ρ m W P)

lemma inside {i : M} (hi : i ∈ S) :
    (h.route r).primary i = h.credit i - mass D i ∧
    (h.route r).reserve i = -φ (a.B j t i) ∧
    (h.route r).extra i = 0 := by
  have hg (x y : ℝ) : exp y*(exp (x-y)-1) = exp x-exp y := by
    rw [mul_sub,← exp_add,show y+(x-y)=x by ring,mul_one]
  simp only [Route.primary,Route.reserve,Route.extra,Route.firstGain,Route.baseGain,
    route,credit,G,U,A,hi,↓reduceIte,hg,mul_zero,and_true]
  unfold Coeff.inc mass norm φ Model.B
  constructor
  · linarith only [c.balance (a.jump j i) (D i)]
  · ring

lemma outside {i : M} (hi : i ∉ S) :
    (h.route r).primary i = a.B j c.q i - norm D i ∧
    (h.route r).reserve i = a.B j t i - norm D i ∧
    (h.route r).extra i = exp (D i)-exp (a.B j c.q i) := by
  have hg (x y : ℝ) : exp y*exp (x-y) = exp x := by
    rw [← exp_add,show y+(x-y)=x by ring]
  simp only [Route.primary,Route.reserve,Route.extra,Route.firstGain,Route.baseGain,
    route,G,U,A,hi,↓reduceIte,exp_zero,sub_self,mul_zero,add_zero,mul_sub,hg,and_true]
  unfold Model.B Coeff.q
  ring

lemma identity (i : M) : (h.route r).exponent i = h.credit i - mass D i := by
  unfold Route.exponent
  by_cases hi : i ∈ S
  · rw [(h.inside r hi).1,(h.inside r hi).2.2,mul_zero,add_zero]
  obtain ⟨hh,_,he⟩ := h.outside r hi
  rw [hh,he]
  simp only [credit,hi,↓reduceIte,route,Coeff.tail,φ,Model.B,mass,norm]
  ring

lemma reserve_bound (i : M) :
    (h.route r).reserve i ≤ (h.route r).primary i + (t-c.q)*ρ*mass D i := by
  by_cases hi : i ∈ S
  · rw [(h.inside r hi).2.1,(h.inside r hi).1]
    have hc := c.useful (z := D i) (h.localData.pos j i) (h.localData.pos (!j) i)
    have hh : 0 ≤ (t-c.q)*ρ*φ (D i) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr c.qt) h.pos) (φ_nn _)
    simp only [credit,hi,↓reduceIte]
    change -φ (a.jump j i+t*a.jump (!j) i) ≤ _-φ (D i)+(t-c.q)*ρ*φ (D i)
    linarith only [hc,hh]
  rw [(h.outside r hi).1,(h.outside r hi).2.1]
  unfold Model.B
  linarith only [mul_le_mul_of_nonneg_left (h.tail i hi) (sub_nonneg.mpr c.qt)]

lemma afford (hm : moment B D ≤ m) : (h.route r).Affordable B := by
  let _ := h.localData.finite
  apply Route.allowance (h.finite r) (h.bdd.weight.int.const_mul ((t-c.q)*ρ))
    (h.reserve_bound r)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hm (mul_nonneg (sub_nonneg.mpr c.qt) h.pos)))
    (mul_nonneg r.hw.le (a.cost_nonneg _))).trans r.fallback

def amount (h : Region B a j c D S ρ) := ∫ i, h.credit i ∂B.intensity

lemma integrable (r : Rates a j c ρ m W P) : Integrable h.credit B.intensity := by
  let _ := h.localData.finite
  have he : h.credit = fun i => (h.route r).exponent i + mass D i := by
    funext i
    rw [h.identity r, sub_add_cancel]
  rw [he]
  exact (h.finite r).net.add h.bdd.weight.int

lemma paid (r : Rates a j c ρ m W P) (ha : Available μ B a j) (hm : moment B D ≤ m) :
    Bound μ (target B a D j t W) (P*exp (h.amount-moment B D)) := by
  let _ := h.localData.finite
  have u := Route.joint (h.finite r) (h.afford r hm) (ha c.v).1 (ha c.r).2
    (ha.at_test c.rational) c.rational.range
  simp_rw [h.identity r] at u
  rw [integral_sub (h.integrable r) h.bdd.weight.int] at u
  exact u

end Region
end Subthree.Poisson
