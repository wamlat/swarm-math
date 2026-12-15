import Subthree.CapCheck
namespace Subthree.Numeric
open Real Poisson Ramsey

namespace Logs

def accept (l : Logs) (p t : Q) := t.eq 0 || l.ok p t

lemma cap {p t : Q} {l : Logs} (h : l.accept p t = true)
    (hp : 0 < p.v) (hp' : p.v ≤ 1) (ht : t.v < 1) :
    J p.v t.v ≤ (l.upper p t).v := by
  rcases Bool.or_eq_true_iff.mp h with hh|hh
  · have he : t.v = 0 := by simpa using Q.eq_iff.mp hh
    rw [he]
    simpa [J] using (l.upper p t).nn
  · exact sound hh hp hp' ht

end Logs

/-- The base already includes the multiplier. The opposite column
has density at least p, weight at most μ and regular fee at most K
at the specified test. -/
structure Market where
  base : Q
  p : Q
  μ : Q
  K : Q

structure Bid where
  main : Q
  full : Q
  atV : Logs
  atT : Logs

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {a : Model Ω M} {j : Bool} {W : ℝ}

structure Encloses (a : Model Ω M) (j : Bool) (W : ℝ) (b : Arm) (z : Market) : Prop where
  hd : 0 < a.D j
  hw : 0 < W
  base : W*a.D j ≤ z.base.v
  p : 0 < z.p.v
  p' : z.p.v ≤ 1
  fee : ∀ t, 0 ≤ t → t < 1 → a.μ (!j)*a.J (!j) t ≤ z.μ.v*J z.p.v t
  regular : a.μ (!j)*a.K (!j) b.r.v ≤ z.μ.v*z.K.v

namespace Bid
variable (u : Bid) (z : Market) (b : Arm) (d : Cut)

def charge (l : Logs) (t : Q) := z.μ*l.upper z.p t

def combo := b.β*charge z u.atV b.v + b.α*(z.μ*z.K)

def ok :=
  u.atV.accept z.p b.v && u.atT.accept z.p b.t &&
  (z.base*(u.combo z b).ehi).le u.main &&
  (z.base*(charge z u.atT b.t).ehi).le u.full &&
  (u.full*((b.t-b.q)*d.ρ*d.m).ehi).le (u.main*(1+b.C))

variable {u z b d}

lemma upper {l : Logs} {t : Q} (e : Encloses a j W b z)
    (h : l.accept z.p t = true) (ht : t.v < 1) :
    a.μ (!j)*a.J (!j) t.v ≤ (charge z l t).v := by
  rw [charge,Q.mul]
  exact (e.fee _ t.nn ht).trans (mul_le_mul_of_nonneg_left
    (l.cap h e.p e.p' ht) z.μ.nn)

lemma price {x : ℝ} {y r : Q} (e : Encloses a j W b z)
    (hx : x ≤ y.v) (hp : (z.base*y.ehi).le r = true) :
    W*(a.D j*exp x) ≤ r.v := by
  have hk := Q.le_iff.mp hp
  rw [Q.mul] at hk
  rw [← mul_assoc]
  exact (mul_le_mul e.base ((exp_le_exp.mpr hx).trans y.ehi_ok)
    (exp_pos _).le z.base.nn).trans hk

lemma quote (e : Encloses a j W b z) (g : b.Good) (h : u.ok z b d = true) :
    W*a.cost (.deleted j b.t.v) ≤ u.full.v ∧
    Nonempty (Rates a j g.coeff d.ρ.v d.m.v W u.main.v) := by
  simp only [ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hv,ht⟩,hm⟩,hf⟩,hh⟩ := h
  have hr : W*a.cost (.deleted j b.t.v) ≤ u.full.v :=
    price e (upper e ht g.t) hf
  let x := (charge z u.atV b.v).v
  let y := z.μ.v*z.K.v
  have hs : (u.combo z b).v = b.β.v*x+(1-b.β.v)*y := by
    simp only [combo,Q.add,Q.mul,g.α,x,y]
  refine ⟨hr,⟨log (a.D j)+x,log (a.D j)+y,?_,?_,e.hw,?_,?_⟩⟩
  · rw [exp_add,exp_log e.hd]
    simp only [Arm.Good.coeff,Q.cast_test,Model.cost]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (upper e hv g.v)) e.hd.le
  · rw [exp_add,exp_log e.hd]
    simp only [Arm.Good.coeff,Q.cast_test,Model.cost]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr e.regular) e.hd.le
  · have he : g.coeff.β*(log (a.D j)+x)+(1-g.coeff.β)*(log (a.D j)+y) =
        log (a.D j)+(u.combo z b).v := by rw [hs]; change b.β.v*_+(1-b.β.v)*_ = _; ring
    rw [he,exp_add,exp_log e.hd]
    exact price e le_rfl hm
  · have hi := Q.le_iff.mp hh
    rw [Q.mul,Q.mul,Q.add,Q.one] at hi
    have hu := ((b.t-b.q)*d.ρ*d.m).ehi_ok
    rw [Q.mul,Q.mul,g.difference] at hu
    exact (mul_le_mul hr hu (exp_pos _).le u.full.nn).trans hi

end Bid
end Subthree.Numeric
