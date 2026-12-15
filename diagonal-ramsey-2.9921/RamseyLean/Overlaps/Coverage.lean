module

public import Overlaps.Sound
public import Overlaps.Table

/-! The degree certificate, including the continuum between tested corners. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert
open Bounds Real

def Ready (i : ℕ) (d : ℝ) := ∃ (s : Setting) (P : Plan s), P.fits d ∧ P.ends i

def slope (i : ℕ) := F i + (400-(i:ℝ)) * (F (i+1) - F i)

lemma Outer.sound {a : Outer} {i : ℕ} (hi : i < 400) (h : a.ok i = true) :
    a.d < S ∧ ∀ d, val a.d ≤ d → Ready i d := by
  simp only [ok, Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨s,hs⟩ := Design.sound h1
  obtain ⟨P,hP,hE,hd⟩ := Row.sound hs hi h3
  have hu : s.u = 0 := by rw [hs.u, of_decide_eq_true h2, val_zero]
  exact ⟨hd,fun _ hd' => ⟨s,P,⟨hP.1.trans_le hd',fun h => False.elim ((ne_of_gt h) hu)⟩,hE⟩⟩

lemma span_ready {i start : ℕ} {s : Span} {d : ℝ} (hi : i < 400) (hs : start < s.stop)
    (ho : s.o.ok = true) (ha : s.lo.ok s.o start i = true) (hb : s.hi.ok s.o s.stop i = true)
    (hd : val start ≤ d) (hd' : d ≤ val s.stop) : Ready i d := by
  obtain ⟨q,hq⟩ := Design.sound ho
  obtain ⟨P,hp,hp',_⟩ := Row.sound hq hi ha
  obtain ⟨Q,hz,hz',_⟩ := Row.sound hq hi hb
  have he := sub_pos.mpr (val_lt hs)
  let t := (d-val start)/(val s.stop-val start)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hd) he.le
  have ht' : t ≤ 1 := (div_le_one he).mpr (by linarith only [hd'])
  refine ⟨q,P.blend Q ht ht',?_, P.blend_ends Q ht ht' hp' hz'⟩
  have h : mix (val start) (val s.stop) t = d := by
    unfold mix t
    field_simp
    ring
  rw [← h]
  exact P.blend_fits Q ht ht' hp hz

lemma segments_ready {i start last : ℕ} {ss : List Span} {d : ℝ} (hi : i < 400)
    (h : segments i last start ss = true) (hd : val start ≤ d) (hd' : d < val last) :
    Ready i d := by
  induction ss generalizing start with
  | nil =>
    simp only [segments, decide_eq_true_eq] at h
    exact False.elim ((not_le.mpr hd') (h ▸ hd))
  | cons s ss ih =>
    simp only [segments,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hs,ho⟩,ha⟩,hb⟩,hrest⟩ := h
    rcases le_total d (val s.stop) with he|he
    · exact span_ready hi hs ho ha hb hd he
    · exact ih hrest he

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
    unfold slope F val
    field_simp
    linarith only [h']
  have ha' : 0 < 1-val a := sub_pos.mpr (val_lt_one ha)
  have h' : exp (-slope i) < 1-val a := (Real.lt_log_iff_exp_lt ha').mp (by linarith)
  linarith

/-- Every admissible degree is covered on the entire horizontal segment.
The second alternative exchanges red and blue, reflecting the segment. -/
theorem coverage {i : ℕ} (hi : 4 ≤ i) (hi' : i < 200) {d : ℝ}
    (hd : 1 - exp (-slope i) ≤ d) : Ready i d ∨ Ready (399-i) (1-d) := by
  obtain ⟨b,hb,ho⟩ := Table.lookup hi hi'
  subst i
  have hbi : b.i < 400 := by omega
  unfold Block.ok at ho
  obtain ⟨hred,hlane⟩ := (Bool.and_eq_true _ _).mp ho
  obtain ⟨hdr,hr⟩ := Outer.sound hbi ((Bool.and_eq_true _ _).mp hred).2
  cases he : b.lane with
  | low cap =>
    rw [he] at hlane
    obtain ⟨hu,h⟩ := (Bool.and_eq_true _ _).mp hlane
    exact Or.inl (hr _ ((slope_test hbi hdr hu (of_decide_eq_true h)).le.trans hd))
  | high a spans =>
    rw [he] at hlane
    obtain ⟨ha,h⟩ := (Bool.and_eq_true _ _).mp hlane
    obtain ⟨hdb,hb⟩ := Outer.sound (by omega : 399-b.i < 400) ha
    rcases le_or_gt (val b.red.d) d with hr'|hr'
    · exact Or.inl (hr _ hr')
    rcases le_or_gt (val a.d) (1-d) with hb'|hb'
    · exact Or.inr (hb _ hb')
    refine Or.inl (segments_ready hbi h ?_ hr')
    rw [val_sub hdb.le, val_S]
    linarith

end Overlaps.Cert
