import Subthree.OuterData

/-! Remove the endpoint calibration and the common exponential
normalization of the one-column witnesses. -/
namespace Subthree.Numeric
open Real Poisson Ramsey

open Grid Marginal Poisson
open Overlaps.Cert (val val_zero mix_const)

lemma red_bound {x p d l c a w : Q} {v : ℝ}
    (hd : logCheck x d = true) (hp : logCheck p l = true)
    (h : (w*(d+c)+l).le a = true) (hw : 0 < w.v) (hv : p.v ≤ v) :
    exp (-(a.v+log v)/w.v) ≤ exp (-c.v)*x.v := by
  have hh := (log_ok hp).trans hv
  have hl := (le_log_iff_exp_le ((exp_pos _).trans_le hh)).mpr hh
  have hb := Q.le_iff.mp h
  rw [Q.add,Q.mul,Q.add] at hb
  apply le_trans _ (mul_le_mul_of_nonneg_left (log_ok hd) (exp_pos (-c.v)).le)
  rw [← exp_add,exp_le_exp,div_le_iff₀ hw]
  linarith only [hl,hb]

lemma blue_bound {x d c w : Q} (hd : logCheck x d = true)
    (h : (w*d).le c = true) (hw : 0 < w.v) : exp (-c.v/w.v) ≤ x.v := by
  have hb := Q.le_iff.mp h
  rw [Q.mul] at hb
  apply le_trans _ (log_ok hd)
  rw [exp_le_exp,div_le_iff₀ hw]
  linarith only [hb]

variable {s : Setting} {P : Plan s} {r : Run P} {L : Lift r} {F : Cost}


namespace OuterData
variable {z : OuterData} {o : Grid.Outer}

theorem covers (hc : L.Calibrated) (hk : Uses L F) (hf : Scales F)
    (ho : Linked o.o s) {u : ℝ} (hi : Interpolates P o.z o.z u)
    (h : z.ok o = true) (hn : z.needs o F) : OneRecord L.a := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h₀,ht⟩,hu⟩,hd⟩,hp⟩,hr⟩,he⟩,hb⟩,hx⟩,hy⟩ := h
  have hzero : s.u = 0 := by rw [ho.u,h₀,val_zero]
  have hw : (fix o.o.w).v = s.w := ho.w.symm
  have hpw : 0 < (fix o.o.w).v := hw.symm ▸ s.hw
  have pe : P.p = (fix o.z.p).v := hi.p.trans (mix_const _ _)
  have pa : P.a = (fix o.z.rates.a).v := hi.a.trans (mix_const _ _)
  have pc : P.c = (fix o.z.rates.c).v := hi.c.trans (mix_const _ _)
  have hl : (z.site o).p.v ≤ r.d₁ := pe.ge.trans r.hd₁.1
  have ha : L.a.D true ≤ z.method.factor*(loadLimit z.rd).D.v := by
    rw [hc.red,pa,← hw]
    exact red_bound hd hp hr hpw hl
  have hc' : L.a.D false ≤ (loadLimit z.bl).D.v := by
    rw [hc.blue,hzero,zero_mul,add_zero,pc,← hw]
    exact blue_bound he hb hpw
  have hz : Within L.a true (z.site o) := by
    apply within_of_density (P.hp.trans_eq pe) hl r.hd₁.2 _ _ _ hc.J₁
    · rw [hc.red]; exact exp_pos _
    · exact ha.trans (mul_le_of_le_one_left (Q.nn _)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (Q.nn _))))
    · change L.a.μ true = (1/fix o.o.w).v
      rw [hc.first,Q.div,Q.one,hw]
  have ht₀ := Q.pos_ok ht
  have ht₁ := Q.lt_one hu
  obtain ⟨hw₁,hw₂⟩ := z.method.weight_ok ht₀ ht₁
  have hem : Encloses L.a false z.method.exactWeight z.solo.blue.b (z.market o) := by
    have hpos : 0 < L.a.D false := by rw [hc.blue]; exact exp_pos _
    refine ⟨hpos,hw₁,?_,hz.p,hz.top,hz.charge,?_⟩
    · change _ ≤ (z.method.weight*(loadLimit z.bl).D).v
      rw [Q.mul]
      exact mul_le_mul hw₂ hc' hpos.le z.method.weight.nn
    · change L.a.μ true * L.a.K true z.method.t.v ≤ (z.site o).μ.v * z.alt.K.v
      rw [hk.red,hz.weight.antisymm (by
        change (1/fix o.o.w).v ≤ _
        rw [hc.first,Q.div,Q.one,hw])]
      exact mul_le_mul_of_nonneg_left (hn _ hl r.hd₁.2) (Q.nn _)
  have hr' : L.a.cost (.deleted true 0) ≤ z.method.factor*z.solo.red.v := by
    simpa [Model.cost,hc.J₂,J,OuterData.solo] using ha
  obtain ⟨b,hc₁,hc₂,hc₃,hc₄,hc₅⟩ :=
    z.solo.sound (hk.off hzero) (exp_pos _) hr' hem hx
  refine ⟨by rw [hc.second,hzero,zero_div],b,hc₁,?_⟩
  exact z.method.finish hy hf hz hl r.hd₁.2 hk.red hn ht₀ ht₁ hc₂ hc₃ hc₄ hc₅

end OuterData
end Subthree.Numeric
