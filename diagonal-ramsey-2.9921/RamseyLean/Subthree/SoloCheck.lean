import Subthree.JointCheck

/-! The one-column certificate. The inactive column can take a
nonzero multiplier, although its mark size is zero. -/
namespace Subthree.Numeric
open Real Poisson Ramsey

open Compare

structure Solo where
  red : Q
  blue : Side
  d : Cut
  Δ : Q

namespace Solo
variable (w : Solo)

def sum := w.red+w.blue.u.main

def ok (z : Market) :=
  w.d.ok && w.d.H.eq w.d.A && w.blue.b.valid && w.blue.b.cap w.d &&
  w.blue.u.ok z w.blue.b w.d && w.blue.u.full.le (w.blue.u.main*w.Δ.elo) &&
  (w.red*w.d.m.decay+w.blue.u.main*w.Δ.ehi).le w.sum &&
  (w.red*w.d.m.decay+w.blue.u.main*(w.d.m*w.blue.b.p).ehi).le w.sum

noncomputable def budget {v z : ℝ} (hz : 0 < z) (hv : 0 < v) (k : w.blue.b.Good) (c : w.d.Good) :
    Budget where
  u := 1
  v := z*v
  t := 0
  s := w.blue.b.t.v
  hu := one_pos
  hv := mul_pos hz hv
  ht := ⟨le_rfl,zero_le_one⟩
  hs := ⟨w.blue.b.t.nn,k.t.le⟩
  P := z*w.red.v
  Q := z*w.blue.u.main.v
  m := w.d.m.v
  hP := mul_nonneg hz.le w.red.nn
  hQ := mul_nonneg hz.le w.blue.u.main.nn
  hm := c.m
  p := 0
  q := w.blue.b.p.v
  fullP := w.red.v
  fullQ := w.blue.u.full.v
  hP' := w.red.nn
  hQ' := w.blue.u.full.nn
  Δ := w.Δ.v
  oneColumn := true

lemma multiply {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
    {a : Model Ω M} {t W P m ρ f : ℝ} {c : Coeff t} (h : Rates a false c ρ m W P)
    (hf : 0 < f) : Nonempty (Rates a false c ρ m (f*W) (f*P)) := by
  refine ⟨h.L,h.N,h.first,h.second,mul_pos hf h.hw,?_,?_⟩
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h.hp hf.le
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h.fallback hf.le

theorem sound {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
    {a : Model Ω M} {v : ℝ} {z : Market} (hz : ∀ i, a.jump false i = 0)
    {fct : ℝ} (hpos : 0 < fct) (hr : a.cost (.deleted true 0) ≤ fct*w.red.v) (hl : Encloses a false v w.blue.b z)
    (h : w.ok z = true) :
    ∃ b, Certificate a b ∧ b.s = w.blue.b.t.v ∧ b.u = 1 ∧ b.v = fct*v ∧
      b.P+b.Q = fct*w.sum.v := by
  simp only [ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc,he⟩,hy⟩,cy⟩,qy⟩,hf⟩,hp⟩,hq⟩ := h
  have k := w.blue.b.valid_ok hy
  have f := Cut.sound hc
  obtain ⟨ey,⟨py⟩⟩ := Bid.quote hl k qy
  let b := w.budget hpos hl.hw k f
  obtain ⟨py'⟩ := multiply py hpos
  have ecap := Arm.cap_ok k cy
  rw [Q.eq_iff.mp he] at ecap
  have e : Single a b := by
    have ht : RationalTest 0 := ⟨⟨0,le_rfl,zero_lt_one⟩,by simp⟩
    refine ⟨rfl,hz,ht,k.coeff,w.d.A.v,w.d.ρ.v,f.a,w.d.ρ.nn,f.rho,?_,py',?_,ecap⟩
    · change 1 * a.cost (.deleted true 0) ≤ fct*w.red.v
      rwa [one_mul]
    · have hh := Q.le_iff.mp hf
      rw [Q.mul] at hh
      simpa only [b,budget,mul_assoc] using mul_le_mul_of_nonneg_left
        (ey.trans (hh.trans (mul_le_mul_of_nonneg_left w.Δ.elo_ok w.blue.u.main.nn))) hpos.le
  refine ⟨b,⟨?_,Or.inl ⟨e⟩⟩,rfl,rfl,rfl,by simp only [b,budget,sum,Q.add,mul_add]⟩
  simp only [sum,Q.le_iff,Q.add,Q.mul] at hp hq
  have h₁ := mul_le_mul_of_nonneg_left w.d.m.decay_ok w.red.nn
  have h₂ := mul_le_mul_of_nonneg_left w.Δ.ehi_ok w.blue.u.main.nn
  have h₃ := mul_le_mul_of_nonneg_left (w.d.m*w.blue.b.p).ehi_ok w.blue.u.main.nn
  rw [Q.mul] at h₃
  change (fct*w.red.v) * exp (-w.d.m.v)+(fct*w.blue.u.main.v) *
    max (exp w.Δ.v) (exp (w.d.m.v*w.blue.b.p.v)) ≤ fct*w.red.v+fct*w.blue.u.main.v
  rw [mul_assoc,mul_assoc fct,← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hpos.le
  rw [mul_max_of_nonneg _ _ w.blue.u.main.nn,add_max]
  exact max_le ((add_le_add h₁ h₂).trans hp) ((add_le_add h₁ h₃).trans hq)

end Solo
end Subthree.Numeric
