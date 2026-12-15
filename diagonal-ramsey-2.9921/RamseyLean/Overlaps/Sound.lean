module

public import Overlaps.Plan

/-! Every accepted row supplies a feasible plan at its degree endpoint. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert
open Bounds Cost Real

lemma indices_iff {j : ℕ} : j ∈ indices ↔ j = 0 ∨ j = 400 ∨ 4 ≤ j ∧ j ≤ 396 := by
  simp only [indices,List.mem_cons,List.mem_range']
  constructor
  · rintro (h|h|⟨i,hi,rfl⟩) <;> omega
  · rintro (h|h|⟨h,h'⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨j-4,by omega,by omega⟩)

lemma Rates.major {r : Rates} {u : ℕ} (h : indices.all (r.supports u) = true) :
    Overlaps.Cert.supports 1 (val r.a) (val r.b) ∧ Overlaps.Cert.supports (val u) (val r.c) (val r.e) := by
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
    unfold F x coordinate val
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
  unfold margin F val x coordinate
  field_simp
  linarith only [ha]

structure Linked (o : Design) (s : Setting) : Prop where
  w : s.w = val o.w
  u : s.u = val o.u
  r : s.r = val o.r
  t : s.q.tilt = val o.mode.tilt
  tpos : 0 < o.mode.tilt
  tlt : o.mode.tilt < S
  k1 : 0 < o.mode.left
  k2 : 0 < o.mode.right
  rp : 0 < o.r
  rl : o.r < S
  f1 : psi s.q.height ≤ psi (actual o.mode.left) + val o.mode.extra
  f2 : psi (s.q.tilt*s.q.height) ≤ psi (actual o.mode.right) + val o.mode.extra

lemma Design.sound {o : Design} (h : o.ok = true) : ∃ s, Linked o s := by
  unfold Design.ok at h
  obtain ⟨hm,hs⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hw,hr,hr'⟩ := of_decide_eq_true hs
  obtain ⟨ht,ht',ha,hb,q,hq,hz,hu,hf,hg⟩ := Mode.sound hm
  have hsq : ∀ y, (val o.u = 0 → y = 0) → y ∈ q.second := by
    intro y hy
    rcases Nat.eq_zero_or_pos o.u with he|he
    · exact hz y he (hy (he ▸ val_zero))
    · exact hu he y
  refine ⟨⟨q,val o.w,val o.u,val o.r,val_pos hw,val_nonneg _,val_pos hr,val_lt_one hr',
    hq.trans_le (val_lt_one ht').le,hsq⟩,?_⟩
  exact ⟨rfl,rfl,rfl,hq,ht,ht',ha,hb,hr,hr',hf,hg⟩

lemma scaled_cost {a b c u w k : ℕ} (h : a*S + u*b + w*c < k*S) :
    val a + val u*val b + val w*val c < val k := by
  have h' : (a:ℝ)*S + (u:ℝ)*b + (w:ℝ)*c < (k:ℝ)*S := by exact_mod_cast h
  have hs := sPos
  unfold val
  field_simp
  linarith only [h']

lemma Row.sound {z : Row} {o : Design} {s : Setting} {d i : ℕ}
    (hs : Linked o s) (hi : i < 400) (h : z.ok o d i = true) :
    ∃ P : Plan s, P.fits (val d) ∧ P.ends i ∧ d < S := by
  simp only [Row.ok, basic, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1,hp⟩,hq⟩,hf⟩,hg⟩,hr⟩,hL⟩,hR⟩,hSup⟩ := h
  obtain ⟨ha,hb,hc,hd,he⟩ := of_decide_eq_true h1
  obtain ⟨hRa,hRb⟩ := of_decide_eq_true hr
  have he' : z.q < S := by omega
  obtain ⟨pa,pb⟩ := JBound.sound ha (hb.trans hc) hs.tpos hs.tlt hp
  obtain ⟨qa,qb⟩ := JBound.sound hd he' hs.tpos hs.tlt hq
  have fa := Fee.sound hs.k1 hs.rp hs.f1 hf
  have fb := Fee.sound hs.k2 (Nat.sub_pos_of_lt hs.rl) hs.f2 hg
  rw [val_sub hs.rl.le,val_S,← hs.r] at fb
  rw [← hs.r] at fa
  rw [← hs.t] at pb qb
  have ra := scaled_cost hRa
  have rb := scaled_cost hRb
  rw [← hs.u, ← hs.w] at ra rb
  have sa := (add_le_add (add_le_add pa (mul_le_mul_of_nonneg_left qb s.hu))
    (mul_le_mul_of_nonneg_left fa s.hw.le)).trans_lt ra
  have sb := (add_le_add (add_le_add pb (mul_le_mul_of_nonneg_left qa s.hu))
    (mul_le_mul_of_nonneg_left fb s.hw.le)).trans_lt rb
  obtain ⟨sup1,sup2⟩ := Rates.major hSup
  rw [← hs.u] at sup2
  let P : Plan s := ⟨val z.p,val z.q,val z.rates.a,val z.rates.b,val z.rates.c,val z.rates.e,
    val_pos ha,val_lt_one (hb.trans hc),val_pos hd,val_lt_one he',
    val_nonneg _,val_nonneg _,val_nonneg _,val_nonneg _,sa,sb,sup1,sup2⟩
  have a := Rates.margin_pos hi.le hL
  have b := Rates.margin_pos (by omega : i+1 ≤ 400) hR
  rw [← hs.u, ← hs.w] at a b
  refine ⟨P,⟨val_lt hb,fun _ => ?_⟩,⟨a,b⟩,hc⟩
  have hsub := val_lt (show z.q < S-d by omega)
  rwa [val_sub hc.le, val_S] at hsub

end Overlaps.Cert
