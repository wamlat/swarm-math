import Subthree.Factors

/-! Soundness of the height, slope and remainder checks. -/
namespace Subthree.Numeric
open Real Poisson Ramsey


structure Cut where
  A : Q
  H : Q
  ρ : Q
  m : Q

namespace Cut
def ok (d : Cut) := d.A.pos && d.H.pos && d.m.pos && d.A.le (d.ρ*d.A.flo)
structure Good (d : Cut) : Prop where
  a : 0 < d.A.v
  h : 0 < d.H.v
  m : 0 < d.m.v
  rho : d.A.v ≤ d.ρ.v*φ d.A.v

lemma sound {d : Cut} (h : d.ok = true) : d.Good := by
  simp only [ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨ha,hh⟩,hm⟩,hr⟩ := h
  have hv := Q.le_iff.mp hr
  rw [Q.mul] at hv
  exact ⟨Q.pos_ok ha,Q.pos_ok hh,Q.pos_ok hm,
    hv.trans (mul_le_mul_of_nonneg_left d.A.flo_ok d.ρ.nn)⟩
end Cut

namespace Arm
variable (b : Arm) (d : Cut)

def fits := d.A.le ((1-(b.t-b.q))*d.H)

def cap := (b.β*((d.H/b.β).fhi-(b.v*d.H).flo)).le ((1+b.p)*d.H.flo) &&
    (b.C*(1+d.ρ*(1-b.q))).le b.p

def point := d.H+b.α*b.t*d.H/b.β

def rise := (b.α*b.t+b.β*(b.t-b.v))*((b.point d).ehi-1)/d.H/(1+b.p)

def fall (s : Q) := (b.α+b.β*(1-b.v*s)*b.v)/(1+b.p)

variable {b d} (h : b.Good)

lemma fits_ok (h : b.Good) (hf : b.fits d = true) : d.A.v ≤ (1-(b.t.v-h.coeff.q))*d.H.v := by
  have he := h.difference
  have ht : (b.t-b.q).v ≤ 1 := by rw [he]; linarith only [h.t,h.coeff.qn]
  unfold fits at hf
  simpa only [Q.mul,Q.complement ht,he] using Q.le_iff.mp hf

lemma cap_ok (h : b.Good) (hc : b.cap d = true) : Caps h.coeff d.H.v d.ρ.v b.p.v := by
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp hc
  have he := Q.le_iff.mp hl
  have hv := Q.le_iff.mp hu
  have hq : b.q.v ≤ 1 := by rw [h.q]; exact h.coeff.qt.trans h.t.le
  rw [Q.mul,Q.mul,Q.add,Q.one] at he
  rw [Q.mul,Q.add,Q.one,Q.mul,Q.complement hq,h.q] at hv
  refine ⟨b.p.nn,?_,hv⟩
  have hf := (sub_le_sub (d.H/b.β).fhi_ok (b.v*d.H).flo_ok).trans
    (Q.sub_bound _ _)
  rw [Q.div,Q.mul] at hf
  change b.β.v*(φ (d.H.v/b.β.v)-φ (((b.v.test h.v).val:ℝ)*d.H.v)) ≤ _
  rw [Q.cast_test]
  exact ((mul_le_mul_of_nonneg_left hf b.β.nn).trans he).trans
    (mul_le_mul_of_nonneg_left d.H.flo_ok (add_nonneg zero_le_one b.p.nn))

lemma point_eq (h : b.Good) (d : Cut) :
    (b.point d).v = h.coeff.highPoint d.H.v := by
  simp only [point,Q.add,Q.div,Q.mul,h.α,Coeff.highPoint,Good.coeff]

lemma rise_ok (h : b.Good) (d : Cut) :
    h.coeff.up d.H.v/(1+b.p.v) ≤ (b.rise d).v := by
  have he := (sub_le_sub (b.point d).ehi_ok (le_refl (1:ℝ)))
  rw [← Q.one] at he
  have hf := he.trans (Q.sub_bound _ _)
  rw [point_eq h,Q.one] at hf
  have ha := sub_nonneg.mpr h.top
  have hm := add_nonneg (mul_nonneg ha b.t.nn) (mul_nonneg b.β.nn (sub_nonneg.mpr h.vt))
  unfold rise
  rw [Q.div,Q.div,Q.add (1:Q),Q.one,Q.mul,Q.add,Q.mul,Q.mul,h.α,Q.sub h.vt]
  apply div_le_div_of_nonneg_right _ (by linarith [b.p.nn])
  unfold Coeff.up
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ d.H.nn
  simp only [Good.coeff,Q.cast_test] at hf ⊢
  exact mul_le_mul_of_nonneg_left hf hm

lemma fall_eq (h : b.Good) {s : Q} (hs : s.v ≤ 1) :
    (b.fall s).v = h.coeff.down s.v/(1+b.p.v) := by
  have hv : (b.v*s).v ≤ 1 := by
    rw [Q.mul]; exact (mul_le_of_le_one_right b.v.nn hs).trans h.v.le
  simp only [fall,Q.div,Q.add,Q.mul,Q.one,h.α,Q.complement hv,Coeff.down,Good.coeff,Q.cast_test]

lemma slope_ok {c : Arm} (h : b.Good) (g : c.Good)
    (hk : (b.rise d).le (c.fall b.t) = true) :
    h.coeff.up d.H.v/(1+b.p.v) ≤ g.coeff.down b.t.v/(1+c.p.v) :=
  (rise_ok h d).trans ((Q.le_iff.mp hk).trans_eq (fall_eq g h.t.le))

end Arm
end Subthree.Numeric
