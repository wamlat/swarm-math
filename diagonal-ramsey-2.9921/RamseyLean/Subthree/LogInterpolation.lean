import Subthree.JointData

/-! From two rounded endpoint inequalities to the actual limiting
density of an arbitrary interpolated plan. -/
namespace Subthree.Numeric
open Real Poisson Ramsey

open Overlaps.Bounds
open Overlaps.Cert (val val_le)

lemma log_ok {x l : Q} (h : logCheck x l = true) : exp (-l.v) ≤ x.v := by
  have hh := Q.le_iff.mp h
  rw [Q.one,Q.mul] at hh
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  exact hh.trans (mul_le_mul_of_nonneg_left l.elo_ok x.nn)

lemma exp_blend {a b p q u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (ha : exp (-a) ≤ p) (hb : exp (-b) ≤ q) :
    exp (-(mix a b u)) ≤ mix p q u := by
  have hh : exp ((1-u)*(-a)+u*(-b)) ≤ (1-u)*exp (-a)+u*exp (-b) :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr hv) hu (by ring)
  rw [show -mix a b u = (1-u)*(-a)+u*(-b) by unfold mix; ring]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hv))
    (mul_le_mul_of_nonneg_left hb hu))

lemma Limit.bound {b : Limit} {w k p q A C : Q} (h : b.ok w k p q A C = true)
    (hw : 0 < w.v) {u d : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hd : mix p.v q.v u ≤ d) :
    exp (-(mix A.v C.v u + k.v*log d)/w.v) ≤ b.D.v := by
  simp only [Limit.ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hb,hp⟩,hq⟩,ha⟩,hc⟩ := h
  have hh := (exp_blend hu hv (log_ok hp) (log_ok hq)).trans hd
  have hl := (le_log_iff_exp_le ((exp_pos _).trans_le hh)).mpr hh
  have hm := Q.le_iff.mp ha
  have hn := Q.le_iff.mp hc
  simp only [Q.add,Q.mul] at hm hn
  apply le_trans _ (log_ok hb)
  rw [exp_le_exp,div_le_iff₀ hw]
  unfold mix at hl ⊢
  linarith only [mul_le_mul_of_nonneg_left hl k.nn,
    mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hv),mul_le_mul_of_nonneg_left hn hu]

lemma min_density {p q : ℕ} {u d : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hd : mix (val p) (val q) u ≤ d) : val (min p q) ≤ d := by
  apply le_trans _ hd
  have h₁ := val_le (min_le_left p q)
  have h₂ := val_le (min_le_right p q)
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hv),mul_le_mul_of_nonneg_left h₂ hu]

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {a : Model Ω M} {j : Bool} {W : ℝ}

lemma within_of_density {x : Site} {d : ℝ}
    (hp : 0 < x.p.v) (h : x.p.v ≤ d) (hd : d ≤ 1)
    (hb : 0 < a.D j) (hc : a.D j ≤ x.D.v)
    (hm : a.μ j = x.μ.v) (hj : a.J j = J d) : Within a j x := by
  refine ⟨hb,hc,hp,h.trans hd,hm.symm ▸ x.μ.nn,hm.le,?_⟩
  intro t ht hu
  rw [hm,hj]
  exact mul_le_mul_of_nonneg_left (J_mono hp h hd ht hu) x.μ.nn

end Subthree.Numeric
