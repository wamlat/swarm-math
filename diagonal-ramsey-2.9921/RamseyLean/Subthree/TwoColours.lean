import Subthree.Segment
import Subthree.Accounts

/-! All entries of Two are numbers or scalar inequalities. The mark
space and the outcome space occur only in the type of the model. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real MeasureTheory Compare
open scoped Classical

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {B : Window Ω M} {a : Model Ω M} {μ : Measure Ω} {b : Budget}

structure Two (a : Model Ω M) (b : Budget) where
  both : b.oneColumn = false
  c : Coeff b.t
  d : Coeff b.s
  A : ℝ
  H : ℝ
  ρ : ℝ
  ha : 0 < A
  hr : 0 ≤ ρ
  hρ : A ≤ ρ*φ A
  hh : 0 < H
  redH : A ≤ (1-(b.t-c.q))*H
  blueH : A ≤ (1-(b.s-d.q))*H
  red : Rates a true c ρ b.m b.u b.P
  blue : Rates a false d ρ b.m b.v b.Q
  fullRed : b.u*a.cost (.deleted true b.t) ≤ b.fullP
  fullBlue : b.v*a.cost (.deleted false b.s) ≤ b.fullQ
  left : Caps c H ρ b.p
  right : Caps d H ρ b.q
  lr : d.up H/(1+b.q) ≤ c.down b.s/(1+b.p)
  rl : c.up H/(1+b.p) ≤ d.down b.t/(1+b.q)

namespace Two
variable (e : Two a b) (l : Local B a)

def big (a : Model Ω M) (b : Budget) (i : M) := max (a.B true b.t i) (a.B false b.s i)
def low (i : M) := max (a.B true e.c.q i) (a.B false e.d.q i)
def S := {i | e.low i ≤ e.A}
def D (i : M) := if i ∈ e.S then big a b i else e.low i

include l in
lemma boundedBig (b : Budget) : Bdd B (big a b) :=
  (l.linear true b.t).high (l.linear false b.s)

lemma boundedLow (l : Local B a) : Bdd B e.low :=
  (l.linear true e.c.q).high (l.linear false e.d.q)

lemma measurableS (l : Local B a) : MeasurableSet e.S :=
  measurableSet_le (e.boundedLow l).meas measurable_const

lemma bounded (l : Local B a) : Bdd B e.D :=
  Bdd.choose (e.measurableS l) (boundedBig l b) (e.boundedLow l)

include l in
lemma dominated (i : M) : e.low i ≤ big a b i :=
  max_le_max
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right e.c.qt (l.pos false i)))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right e.d.qt (l.pos true i)))

include l in
lemma chain (i : M) : e.low i ≤ e.D i ∧ e.D i ≤ big a b i := by
  unfold D
  split
  · exact ⟨e.dominated l i,le_rfl⟩
  · exact ⟨le_rfl,e.dominated l i⟩

include l in
lemma first (i : M) : a.jump true i ≤ e.D i :=
  (le_add_of_nonneg_right (mul_nonneg e.c.qn (l.pos false i))).trans
    ((le_max_left _ _).trans (e.chain l i).1)

include l in
lemma second (i : M) : a.jump false i ≤ e.D i :=
  (le_add_of_nonneg_right (mul_nonneg e.d.qn (l.pos true i))).trans
    ((le_max_right _ _).trans (e.chain l i).1)

include l in
lemma nn (i : M) : 0 ≤ e.D i := (l.pos true i).trans (e.first l i)

lemma off {i : M} (hi : i ∉ e.S) : e.D i ≤ e.ρ*mass e.D i := by
  apply from_threshold e.ha _ e.hρ e.hr
  rw [D,ite_eq_right hi]
  exact (not_le.mp hi).le

theorem redRegion (e : Two a b) (l : Local B a) : Region B a true e.c e.D e.S e.ρ where
  localData := l
  pos := e.hr
  bdd := e.bounded l
  meas := e.measurableS l
  small i hi := by rw [D,ite_eq_left hi]; exact le_max_left _ _
  large i hi := by rw [D,ite_eq_right hi]; exact le_max_left _ _
  tail i hi := (e.second l i).trans (e.off hi)

theorem blueRegion (e : Two a b) (l : Local B a) : Region B a false e.d e.D e.S e.ρ where
  localData := l
  pos := e.hr
  bdd := e.bounded l
  meas := e.measurableS l
  small i hi := by rw [D,ite_eq_left hi]; exact le_max_right _ _
  large i hi := by rw [D,ite_eq_right hi]; exact le_max_right _ _
  tail i hi := (e.first l i).trans (e.off hi)

lemma height {x y t q A H : ℝ} (ha : 0 < A)
    (hp : A ≤ (1-(t-q))*H) (hH : 0 < H) (he : x+q*y ≤ A)
    (hl : q ≤ t) (hy : y ≤ x+t*y) : x+t*y ≤ H := by
  have h : 0 < 1-(t-q) :=
    pos_of_mul_pos_left (ha.trans_le hp) hH.le
  apply le_of_mul_le_mul_left _ h
  linarith only [he,hp,mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hl)]

include l in
lemma smallHeight {i : M} (hi : i ∈ e.S) : e.D i ≤ e.H := by
  have he : e.low i ≤ e.A := hi
  have hr := (le_max_left _ _).trans he
  have hb := (le_max_right _ _).trans he
  have h₁ := e.first l i
  have h₂ := e.second l i
  rw [D,ite_eq_left hi] at h₁ h₂ ⊢
  unfold big at h₁ h₂ ⊢
  rcases le_total (a.B true b.t i) (a.B false b.s i) with h|h
  · rw [max_eq_right h] at h₁ ⊢
    exact height e.ha e.blueH e.hh hb e.d.qt h₁
  · rw [max_eq_left h] at h₂ ⊢
    exact height e.ha e.redH e.hh hr e.c.qt h₂

end Two
end Subthree.Poisson
