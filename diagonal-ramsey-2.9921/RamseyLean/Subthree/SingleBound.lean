import Subthree.DoubleBound

/-! The one-column comparison. Only the second colour needs
interpolation, and its first mark coordinate vanishes. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real MeasureTheory Compare
open scoped Classical

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {B : Window Ω M} {a : Model Ω M} {μ : Measure Ω} {b : Budget}


structure Single (a : Model Ω M) (b : Budget) where
  one : b.oneColumn = true
  zero : ∀ i, a.jump false i = 0
  redTest : RationalTest b.t
  d : Coeff b.s
  A : ℝ
  ρ : ℝ
  ha : 0 < A
  hr : 0 ≤ ρ
  hρ : A ≤ ρ*φ A
  red : b.u*a.cost (.deleted true b.t) ≤ b.P
  blue : Rates a false d ρ b.m b.v b.Q
  fullBlue : b.v*a.cost (.deleted false b.s) ≤ b.Q*exp b.Δ
  cap : Caps d A ρ b.q

namespace Single
variable (e : Single a b) (l : Local B a)

def S := {i | a.jump true i ≤ e.A}

include e in
lemma first : a.B true b.t = a.jump true := by
  funext i
  simp [Model.B,e.zero]

include e l in
lemma second {s : ℝ} (hs : s ≤ 1) (i : M) : a.B false s i ≤ a.jump true i := by
  simp only [Model.B,Bool.not_false,e.zero,zero_add]
  exact mul_le_of_le_one_left (l.pos true i) hs

theorem region (e : Single a b) (l : Local B a) :
    Region B a false e.d (a.jump true) e.S e.ρ where
  localData := l
  pos := e.hr
  bdd := l.bdd true
  meas := measurableSet_le (a.jumpMeas _) measurable_const
  small i _ := e.second l b.hs.2 i
  large i _ := e.second l (e.d.qt.trans b.hs.2) i
  tail _ hi := from_threshold e.ha (not_le.mp hi).le e.hρ e.hr

lemma credit (i : M) :
    (e.region l).credit i ≤ (1+b.q)*mass (a.jump true) i := by
  by_cases hi : i ∈ e.S
  · have he := endpoint e.d e.ha (l.pos true i) (show a.jump true i ≤ e.A from hi) e.cap.low
    simp only [Region.credit,hi,↓reduceIte,e.zero,Bool.not_false,Coeff.inc,Coeff.star,
      mul_zero,sub_zero,zero_add]
    exact he
  · have hh : a.jump true i ≤ e.ρ*φ (a.jump true i) :=
      from_threshold e.ha (not_le.mp hi).le e.hρ e.hr
    have hu : e.d.q ≤ 1 := e.d.qt.trans b.hs.2
    let x := a.jump true i
    have hm := φ_nn (e.d.q*x)
    have hd : exp x-exp (e.d.q*x) ≤ (1+e.ρ*(1-e.d.q))*φ x := by
      change x ≤ e.ρ * φ x at hh
      unfold φ at hm hh ⊢
      linarith only [hm,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hu)]
    simp only [Region.credit,hi,↓reduceIte,e.zero,Bool.not_false,Coeff.tail,zero_add]
    change φ x - φ (e.d.q*x) + e.d.C*(exp x - exp (e.d.q*x)) ≤ (1+b.q)*φ x
    linarith only [hm,mul_le_mul_of_nonneg_left hd e.d.hc,
      mul_le_mul_of_nonneg_right e.cap.high (φ_nn x)]

lemma amount :
    (e.region l).amount-moment B (a.jump true) ≤ moment B (a.jump true)*b.q := by
  let _ := l.finite
  have he := integral_mono ((e.region l).integrable e.blue)
    ((l.bdd true).weight.int.const_mul (1+b.q)) (e.credit l)
  rw [integral_const_mul] at he
  unfold Region.amount moment
  linarith only [he]

theorem paid (e : Single a b) (l : Local B a) (h : Background B a μ)
    (ha : ∀ j, Available μ B a j) (hp : b.Pass) : Paid B μ a b.toTest (b.P+b.Q) := by
  let _ := l.finite
  simp only [Budget.Pass,e.one,↓reduceIte] at hp
  have hr := direct l (ha true) e.redTest b.hu.le e.red (l.bdd true)
    (fun i => (congrFun e.first i).le)
  rw [e.first] at hr
  have hs := solo b.hP b.hQ (moment_nn B (a.jump true)) hp
  by_cases high : b.m ≤ moment B (a.jump true)
  · rw [ite_eq_left high] at hs
    have hb := direct l (ha false) e.d.rational b.hv.le e.fullBlue (l.bdd true)
      (e.second l b.hs.2)
    have hx := mul_nonneg b.hQ (exp_pos b.Δ).le
    apply common h (l.bdd true).meas (l.pos true) (l.bdd true).normed.int
      hr hb (mul_nonneg b.hP (exp_pos _).le) (mul_nonneg hx (exp_pos _).le)
    exact (add_le_add le_rfl (mul_le_of_le_one_right hx (exp_le_one_iff.mpr
      (neg_nonpos.mpr (moment_nn _ _))))).trans hs
  · rw [ite_eq_right high] at hs
    have hb := (e.region l).paid e.blue (ha false) (not_le.mp high).le
    apply common h (l.bdd true).meas (l.pos true) (l.bdd true).normed.int hr hb
      (mul_nonneg b.hP (exp_pos _).le) (mul_nonneg b.hQ (exp_pos _).le)
    exact (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (e.amount l)) b.hQ)).trans hs

end Single
end Subthree.Poisson
