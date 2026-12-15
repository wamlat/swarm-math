import Subthree.Checks
import Subthree.Cover

/-! Soundness of the rounded table. This step uses the exact rate
integers. In particular, it makes no calls to a numerical library. -/
noncomputable section
namespace Subthree
open Overlaps Overlaps.Bounds Real
open Overlaps.Cert (S val sPos val_S val_lt val_nonneg val_pos val_zero val_le
  val_lt_one val_sub upper upper_ok strong_mix weak_mix mix_nn mix_pos mix_lt)

namespace Plan
variable {s : Setting} (P Q : Plan s) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)

def blend (hv : 0 ≤ v) (hv' : v ≤ 1) : Plan s where
  p := mix P.p Q.p v
  z := mix P.z Q.z v
  a := mix P.a Q.a v
  b := mix P.b Q.b v
  c := mix P.c Q.c v
  e := mix P.e Q.e v
  hp := mix_pos hv hv' P.hp Q.hp
  hp' := mix_lt hv hv' P.hp' Q.hp'
  hz := mix_pos hv hv' P.hz Q.hz
  hz' := mix_lt hv hv' P.hz' Q.hz'
  ha := mix_nn hv hv' P.ha Q.ha
  hb := mix_nn hv hv' P.hb Q.hb
  hc := mix_nn hv hv' P.hc Q.hc
  he := mix_nn hv hv' P.he Q.he
  sup1 := by
    intro j hj
    have h := weak_mix hv hv' (P.sup1 j hj) (Q.sup1 j hj)
    unfold mix at h ⊢
    linarith only [h]
  sup2 := by
    intro j hj
    have h := weak_mix hv hv' (P.sup2 j hj) (Q.sup2 j hj)
    unfold mix at h ⊢
    linarith only [h]

include hv hv' in
lemma blend_fits {d e : ℝ} (a : P.fits d) (b : Q.fits e) :
    (P.blend Q hv hv').fits (mix d e v) := by
  refine ⟨strong_mix hv hv' a.1 b.1, fun h => ?_⟩
  change mix P.z Q.z v < _
  rw [show 1 - mix d e v = mix (1-d) (1-e) v by unfold mix; ring]
  exact strong_mix hv hv' (a.2 h) (b.2 h)

include hv hv' in
lemma blend_ends {i : ℕ} (a : P.ends i) (b : Q.ends i) : (P.blend Q hv hv').ends i := by
  have h (l f : ℝ) : (P.blend Q hv hv').slack l f = mix (P.slack l f) (Q.slack l f) v := by
    simp only [slack,margin,blend,mix]
    ring
  unfold ends
  rw [h,h]
  exact ⟨mix_pos hv hv' a.1 b.1,mix_pos hv hv' a.2 b.2⟩

end Plan
namespace Grid

lemma height_eq (j : ℕ) : F j = val (ordinate j) := by
  unfold F ordinate
  split <;> norm_num [initial,height,val,S]

lemma Rates.major {r : Rates} {u : ℕ} (h : indices.all (r.supports u) = true) :
    Subthree.supports 1 (val r.a) (val r.b) ∧ Subthree.supports (val u) (val r.c) (val r.e) := by
  have hs := sPos
  have aux (j : ℕ) (hj : j ∈ indices) :
      1*F j ≤ x j * val r.a + (1-x j) * val r.b ∧
      val u*F j ≤ x j * val r.c + (1-x j) * val r.e := by
    have h' := List.all_eq_true.mp h j hj
    unfold Rates.supports at h'
    obtain ⟨a,b⟩ := of_decide_eq_true h'
    have hj' : j ≤ 400 := by rw [indices_iff] at hj; omega
    have ha : 400*(ordinate j:ℝ) ≤ (j:ℝ)*r.a + ((400-j:ℕ):ℝ)*r.b := by exact_mod_cast a
    have hb : (u:ℝ)*400*ordinate j ≤ (S:ℝ)*((j:ℝ)*r.c + ((400-j:ℕ):ℝ)*r.e) := by exact_mod_cast b
    rw [Nat.cast_sub hj'] at ha hb
    push_cast at ha hb
    rw [height_eq]
    unfold x coordinate val
    constructor <;> field_simp <;> linarith only [ha,hb]
  exact ⟨fun j hj => (aux j hj).1,fun j hj => (aux j hj).2⟩

lemma Rates.margin_pos {r : Rates} {o : Design} {j : ℕ} (hj : j ≤ 400)
    (h : r.gap o j = true) :
    0 < margin (val o.w) (val o.u) (val r.a) (val r.b) (val r.c) (val r.e) (x j) (F j) := by
  have hs := sPos
  unfold gap at h
  have ha : (S:ℝ)*(((400-j:ℕ):ℝ)*((r.a:ℝ)+r.e) + (j:ℝ)*((r.b:ℝ)+r.c)) <
      400*((S:ℝ)+o.w+o.u)*ordinate j := by exact_mod_cast of_decide_eq_true h
  rw [Nat.cast_sub hj] at ha
  push_cast at ha
  rw [height_eq]
  unfold margin val x coordinate
  field_simp
  linarith only [ha]


structure Linked (o : Design) (s : Setting) : Prop where
  w : s.w = val o.w
  u : s.u = val o.u

lemma Design.sound {o : Design} (h : o.ok = true) : ∃ s, Linked o s :=
  ⟨⟨val o.w, val o.u, val_pos (of_decide_eq_true h), val_nonneg _⟩, rfl,rfl⟩

structure Terms {s : Setting} (P : Plan s) (z : Row) : Prop where
  p : P.p = val z.p
  q : P.z = val z.q
  a : P.a = val z.rates.a
  c : P.c = val z.rates.c

lemma Row.sound {z : Row} {o : Design} {s : Setting} {d i : ℕ}
    (hs : Linked o s) (hi : i < 400) (h : z.ok o d i = true) :
    ∃ P : Plan s, P.fits (val d) ∧ P.ends i ∧ d < S ∧ Terms P z := by
  simp only [Row.ok, basic, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1,hL⟩,hR⟩,hSup⟩ := h
  obtain ⟨ha,hb,hc,hd,he⟩ := of_decide_eq_true h1
  obtain ⟨hA,hB⟩ := Rates.major hSup
  rw [← hs.u] at hB
  let P : Plan s := ⟨val z.p,val z.q,val z.rates.a,val z.rates.b,val z.rates.c,val z.rates.e,
    val_pos ha,val_lt_one (hb.trans hc),val_pos hd,val_lt_one (by omega),
    val_nonneg _,val_nonneg _,val_nonneg _,val_nonneg _,hA,hB⟩
  refine ⟨P,⟨val_lt hb,fun _ => ?_⟩,⟨?_,?_⟩,hc,⟨rfl,rfl,rfl,rfl⟩⟩
  · have h' := val_lt_one he
    change val z.q < _
    unfold val at h' ⊢
    rw [Nat.cast_add,add_div] at h'
    linarith
  · unfold Plan.slack
    rw [hs.w,hs.u]
    exact Rates.margin_pos hi.le hL
  · unfold Plan.slack
    rw [hs.w,hs.u]
    exact Rates.margin_pos (by omega) hR

lemma slope_test {i a l : ℕ} (hi : i < 400) (ha : a < S) (hu : upper S (S-a) l = true)
    (h : l + (400-i)*ordinate i < ordinate i + (400-i)*ordinate (i+1)) :
    val a < 1 - exp (-slope i) := by
  have hs := sPos
  have hlog := upper_ok (by decide : 0 < S) (Nat.sub_pos_of_lt ha) hu
  have he : (S:ℝ)/((S-a:ℕ):ℝ) = (1-val a)⁻¹ := by
    rw [← val_S, ← val_sub ha.le, val, inv_div]
  rw [he, Real.log_inv] at hlog
  have hh : val l < slope i := by
    have h' : (l:ℝ) + ((400-i:ℕ):ℝ)*ordinate i <
        (ordinate i:ℝ) + ((400-i:ℕ):ℝ)*ordinate (i+1) := by exact_mod_cast h
    rw [Nat.cast_sub hi.le] at h'
    push_cast at h'
    unfold slope
    rw [height_eq,height_eq]
    unfold val
    field_simp
    linarith only [h']
  have ha' : 0 < 1-val a := sub_pos.mpr (val_lt_one ha)
  have h' : exp (-slope i) < 1-val a := (Real.lt_log_iff_exp_lt ha').mp (by linarith)
  linarith

end Grid
end Subthree
