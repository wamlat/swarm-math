import Subthree.PriceCheck
import Subthree.WindowBridge

/-! One pair of branches sharing one cutoff and mass budget. -/
namespace Subthree.Numeric
open Real Poisson Ramsey

open Compare

structure Side where
  b : Arm
  u : Bid
  K : Q

structure Duo where
  x : Side
  y : Side
  d : Cut

namespace Q

def decay (m : Q) := 1 / m.elo

lemma decay_ok (m : Q) : exp (-m.v) ≤ m.decay.v := by
  have he : 0 < m.elo.v := by
    have hp : 1 ≤ (expBelow m.floor).v := by
      have hd : Overlaps.Cert.den ≤ Overlaps.Cert.poly m.floor := by
        unfold Overlaps.Cert.poly Overlaps.Cert.den
        rw [pow_zero,mul_one]
        omega
      rw [v,le_div_iff₀ (dp _),one_mul]
      exact_mod_cast Nat.pow_le_pow_left hd 8
    have hl : (expBelow m.floor).d ≤ (expBelow m.floor).n := by
      rw [v,le_div_iff₀ (dp _),one_mul] at hp
      exact_mod_cast hp
    exact Overlaps.Cert.val_pos (Nat.div_pos
      (hl.trans (Nat.le_mul_of_pos_right _ (show 0 < Overlaps.Cert.S by decide))) (expBelow m.floor).hd)
  rw [decay,div,one,exp_neg,one_div]
  exact inv_anti₀ he (elo_ok _)

end Q

namespace Duo
variable (s : Duo)

def sum := s.x.u.main+s.y.u.main

def pass :=
  (s.x.u.full*s.d.m.decay+s.y.u.full).le s.sum &&
  (s.x.u.full+s.y.u.full*s.d.m.decay).le s.sum &&
  (s.x.u.main*(s.d.m*s.x.b.p).ehi+s.y.u.main*s.d.m.decay).le s.sum &&
  (s.x.u.main*s.d.m.decay+s.y.u.main*(s.d.m*s.y.b.p).ehi).le s.sum

def ok (r l : Market) :=
  s.d.ok && s.x.b.valid && s.y.b.valid && s.x.b.fits s.d && s.y.b.fits s.d &&
  s.x.b.cap s.d && s.y.b.cap s.d &&
  (s.x.b.rise s.d).le (s.y.b.fall s.x.b.t) && (s.y.b.rise s.d).le (s.x.b.fall s.y.b.t) &&
  s.x.u.ok r s.x.b s.d && s.y.u.ok l s.y.b s.d && s.pass

noncomputable def budget {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (g : s.x.b.Good)
    (k : s.y.b.Good) (hc : s.d.Good) : Budget where
  u := u
  v := v
  t := s.x.b.t.v
  s := s.y.b.t.v
  hu := hu
  hv := hv
  ht := ⟨s.x.b.t.nn,g.t.le⟩
  hs := ⟨s.y.b.t.nn,k.t.le⟩
  P := s.x.u.main.v
  Q := s.y.u.main.v
  m := s.d.m.v
  hP := s.x.u.main.nn
  hQ := s.y.u.main.nn
  hm := hc.m
  p := s.x.b.p.v
  q := s.y.b.p.v
  fullP := s.x.u.full.v
  fullQ := s.y.u.full.v
  hP' := s.x.u.full.nn
  hQ' := s.y.u.full.nn
  Δ := 0
  oneColumn := false

lemma passes {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (g : s.x.b.Good)
    (k : s.y.b.Good) (hc : s.d.Good) (h : s.pass = true) :
    (s.budget hu hv g k hc).Pass := by
  simp only [pass,sum,Bool.and_eq_true,Q.le_iff,Q.add,Q.mul] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  have hl (p : Q) := mul_le_mul_of_nonneg_left s.d.m.decay_ok p.nn
  have hh (p x : Q) : p.v*exp (s.d.m.v*x.v) ≤ p.v*(s.d.m*x).ehi.v := by
    rw [← Q.mul]
    exact mul_le_mul_of_nonneg_left (Q.ehi_ok _) p.nn
  exact ⟨(add_le_add (hl _) le_rfl).trans h₁,(add_le_add le_rfl (hl _)).trans h₂,
    (add_le_add (hh _ _) (hl _)).trans h₃,(add_le_add (hl _) (hh _ _)).trans h₄⟩

theorem sound {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
    {a : Model Ω M} {u v : ℝ} {r l : Market} (hr : Encloses a true u s.x.b r)
    (hl : Encloses a false v s.y.b l) (h : s.ok r l = true) :
    ∃ b, Certificate a b ∧ b.t = s.x.b.t.v ∧ b.s = s.y.b.t.v ∧ b.u = u ∧ b.v = v ∧
      b.P+b.Q = s.sum.v := by
  simp only [ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc,hx⟩,hy⟩,fx⟩,fy⟩,cx⟩,cy⟩,rx⟩,ry⟩,qx⟩,qy⟩,hp⟩ := h
  have g := s.x.b.valid_ok hx
  have k := s.y.b.valid_ok hy
  have f := Cut.sound hc
  obtain ⟨ex,⟨px⟩⟩ := Bid.quote hr g qx
  obtain ⟨ey,⟨py⟩⟩ := Bid.quote hl k qy
  let b := s.budget hr.hw hl.hw g k f
  have e : Two a b :=
    ⟨rfl,g.coeff,k.coeff,s.d.A.v,s.d.H.v,s.d.ρ.v,f.a,s.d.ρ.nn,f.rho,f.h,
      Arm.fits_ok g fx,Arm.fits_ok k fy,px,py,ex,ey,Arm.cap_ok g cx,Arm.cap_ok k cy,
      Arm.slope_ok k g ry,Arm.slope_ok g k rx⟩
  exact ⟨b,⟨s.passes hr.hw hl.hw g k f hp,Or.inr ⟨e⟩⟩,rfl,rfl,rfl,rfl,(Q.add _ _).symm⟩

end Duo
end Subthree.Numeric
