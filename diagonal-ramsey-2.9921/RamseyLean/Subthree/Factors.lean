import Subthree.EntropyCharge
import Subthree.Segment

/-! Parameters for one branch of the scalar tests. The rational
mixture is checked exactly, even when its denominator is large. -/
namespace Subthree.Numeric
open Real Poisson Ramsey

namespace Q

def rat (x : Q) : ℚ := (x.n:ℚ)/x.d

lemma cast_rat (x : Q) : (x.rat:ℝ) = x.v := by simp [rat,v]

def test (x : Q) (h : x.v < 1) : Ratio :=
  ⟨x.rat,by exact_mod_cast (show (0:ℝ) ≤ x.rat by rw [cast_rat]; exact x.nn),
    by exact_mod_cast (show (x.rat:ℝ) < 1 by rw [cast_rat]; exact h)⟩

lemma cast_test (x : Q) (h : x.v < 1) : ((x.test h).val:ℝ) = x.v := x.cast_rat

lemma rational (x : Q) (h : x.v < 1) : RationalTest x.v := ⟨x.test h,(x.cast_test h).symm⟩

lemma le_one {x : Q} (h : x.le 1 = true) : x.v ≤ 1 := by simpa using le_iff.mp h
lemma lt_one {x : Q} (h : x.lt 1 = true) : x.v < 1 := by simpa using lt_iff.mp h
lemma complement {x : Q} (h : x.v ≤ 1) : (1-x).v = 1-x.v := by
  rw [sub (by simpa using h),one]

end Q

structure Arm where
  t : Q
  v : Q
  r : Q
  β : Q
  C : Q
  p : Q

namespace Arm
variable (b : Arm)

def q := b.β*b.v
def α := 1-b.β
def valid := b.β.pos && b.β.le 1 && b.t.lt 1 && b.r.lt 1 && b.v.le b.t &&
  b.t.eq (b.q + b.α*b.r)

structure Good (b : Arm) : Prop where
  pos : 0 < b.β.v
  top : b.β.v ≤ 1
  t : b.t.v < 1
  r : b.r.v < 1
  vt : b.v.v ≤ b.t.v
  mix : b.t.v = b.β.v*b.v.v+(1-b.β.v)*b.r.v

lemma valid_ok (h : b.valid = true) : b.Good := by
  simp only [valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hp,hu⟩,ht⟩,hr⟩,hv⟩,he⟩ := h
  refine ⟨Q.pos_ok hp,Q.le_one hu,Q.lt_one ht,Q.lt_one hr,Q.le_iff.mp hv,?_⟩
  have hm := Q.eq_iff.mp he
  rw [q,α,Q.add,Q.mul,Q.mul,Q.complement (Q.le_one hu)] at hm
  exact hm

variable {b} (h : b.Good)

lemma Good.v (h : b.Good) : b.v.v < 1 := h.vt.trans_lt h.t

noncomputable def Good.coeff (h : b.Good) : Coeff b.t.v where
  rational := b.t.rational h.t
  v := b.v.test h.v
  r := b.r.test h.r
  β := b.β.v
  pos := h.pos
  top := h.top
  vt := by rw [Q.cast_test]; exact h.vt
  mix := by rw [Q.cast_test,Q.cast_test]; exact h.mix
  C := b.C.v
  hc := b.C.nn

lemma Good.q (h : b.Good) : b.q.v = h.coeff.q := by
  simp only [Arm.q,Q.mul,Coeff.q,coeff,Q.cast_test]

lemma Good.α (h : b.Good) : b.α.v = 1-b.β.v := Q.complement h.top

lemma Good.difference (h : b.Good) : (b.t-b.q).v = b.t.v-h.coeff.q := by
  rw [Q.sub (by rw [h.q]; exact h.coeff.qt), h.q]

end Arm
end Subthree.Numeric
