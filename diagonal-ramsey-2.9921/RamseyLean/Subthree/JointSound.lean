import Subthree.FeeTests

/-! A checked two-column witness excludes every interpolated state
on its interval, subject to the stated regular fee estimates. -/
namespace Subthree.Numeric
open Real Poisson Ramsey

open Marginal Grid Overlaps.Bounds
open Overlaps.Cert (val val_pos)

variable {s : Setting} {P : Plan s} {r : Run P} {L : Lift r} {F : Cost}


/-- The inactive coordinate has identically zero marks. Both active
regular fees use the same function at their limiting densities. -/
structure Uses (L : Lift r) (F : Cost) : Prop where
  red : L.a.K true = F r.d₁
  blue : L.a.K false = F r.d₂
  off : s.u = 0 → ∀ i, L.a.jump false i = 0

namespace Joint
variable {z : Joint} {b : Grid.Span}

theorem covers (hc : L.Calibrated) (hk : Uses L F) (hf : Scales F)
    (ho : Linked b.o s) {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hi : Interpolates P b.lo b.hi u)
    (h : z.ok b = true) (hn : z.needs b F) : TwoRecord L.a := by
  simp only [ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hp,hq⟩,ha⟩,he⟩,h₁⟩,h₂⟩,ht⟩ := h
  have hw : (fix b.o.w).v = s.w := ho.w.symm
  have hU : (fix b.o.u).v = s.u := ho.u.symm
  have hr := hi.p.symm.le.trans r.hd₁.1
  have hb := hi.q.symm.le.trans r.hd₂.1
  have pl : (z.left b).p.v ≤ r.d₁ := min_density hu hv hr
  have pr : (z.right b).p.v ≤ r.d₂ := min_density hu hv hb
  have hx : Within L.a true (z.left b) := by
    apply within_of_density (Q.pos_ok hp) pl r.hd₁.2 _ _ _ hc.J₁
    · rw [hc.red]; exact exp_pos _
    · have e := Limit.bound ha (hw.symm ▸ s.hw) hu hv hr
      rw [hw,Q.one,one_mul, Q.fix_v b.lo.rates.a, Q.fix_v b.hi.rates.a,← hi.a] at e
      rw [hc.red]; exact e
    · change L.a.μ true = (1/fix b.o.w).v
      rw [hc.first,Q.div,Q.one,hw]
  have hy : Within L.a false (z.right b) := by
    apply within_of_density (Q.pos_ok hq) pr r.hd₂.2 _ _ _ hc.J₂
    · rw [hc.blue]; exact exp_pos _
    · have e := Limit.bound he (hw.symm ▸ s.hw) hu hv hb
      rw [hw,hU,Q.fix_v b.lo.rates.c,Q.fix_v b.hi.rates.c,← hi.c] at e
      rw [hc.blue]; exact e
    · change L.a.μ false = (fix b.o.u/fix b.o.w).v
      rw [hc.second,Q.div,hU,hw]
  obtain ⟨hL,hR,hK⟩ := hn
  apply z.tests.sound hx hy _ _ ht
  · intro j
    cases j
    · exact hR.fee hf hy pr r.hd₂.2 hk.blue h₂
    · exact hL.fee hf hx pl r.hd₁.2 hk.red h₁
  · intro i j
    unfold Trial.costs
    rw [hk.blue,hk.red]
    exact ⟨(hK i j).1 _ pr r.hd₂.2, (hK i j).2 _ pl r.hd₁.2⟩

end Joint
end Subthree.Numeric
