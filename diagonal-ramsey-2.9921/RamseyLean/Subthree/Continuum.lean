import Subthree.Geometry

/-! The continuum between adjacent degree endpoints. The two interior
thresholds and both prices are interpolated together. -/
noncomputable section
namespace Subthree.Grid
open Real Overlaps Overlaps.Bounds
open Overlaps.Cert (S val sPos val_S val_lt val_zero val_sub val_le mix_const)

def Block.uses (b : Block) (o : Design) (x y : Row) : Prop :=
  (o = b.red.o ∧ x = b.red.z ∧ y = b.red.z) ∨
    match b.lane with
    | .low _ => False
    | .high a ss => (o = a.o ∧ x = a.z ∧ y = a.z) ∨
        ∃ sp ∈ ss, o = sp.o ∧ x = sp.lo ∧ y = sp.hi

structure Interpolates {s : Setting} (P : Plan s) (x y : Row) (v : ℝ) : Prop where
  p : P.p = mix (val x.p) (val y.p) v
  q : P.z = mix (val x.q) (val y.q) v
  a : P.a = mix (val x.rates.a) (val y.rates.a) v
  c : P.c = mix (val x.rates.c) (val y.rates.c) v

def Pays (o : Design) (x y : Row) : Prop :=
  ∀ {s : Setting} (P : Plan s), Linked o s → ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
    Interpolates P x y v → P.Admissible

lemma Outer.sound {a : Outer} {i : ℕ} (hi : i < 400) (h : a.ok i = true)
    (hp : Pays a.o a.z a.z) : a.d < S ∧ ∀ d, val a.d ≤ d → Ready i d := by
  simp only [ok, Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨s,hs⟩ := Design.sound h1
  obtain ⟨P,hP,hE,hd,hT⟩ := Row.sound hs hi h3
  have hu : s.u = 0 := by rw [hs.u, of_decide_eq_true h2, val_zero]
  refine ⟨hd,fun _ hd' => ⟨s,P,⟨hP.1.trans_le hd',fun h => False.elim ((ne_of_gt h) hu)⟩,
      hE,hp P hs 0 le_rfl zero_le_one ?_⟩⟩
  constructor <;> rw [mix_const] <;> first | exact hT.p | exact hT.q | exact hT.a | exact hT.c

lemma span_ready {i start : ℕ} {s : Span} {d : ℝ} (hi : i < 400) (hs : start < s.stop)
    (ho : s.o.ok = true) (ha : s.lo.ok s.o start i = true) (hb : s.hi.ok s.o s.stop i = true)
    (hpays : Pays s.o s.lo s.hi) (hd : val start ≤ d) (hd' : d ≤ val s.stop) : Ready i d := by
  obtain ⟨q,hq⟩ := Design.sound ho
  obtain ⟨P,hp,hp',_,hT⟩ := Row.sound hq hi ha
  obtain ⟨Q,hz,hz',_,hU⟩ := Row.sound hq hi hb
  have he := sub_pos.mpr (val_lt hs)
  let t := (d-val start)/(val s.stop-val start)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hd) he.le
  have ht' : t ≤ 1 := (div_le_one he).mpr (by linarith only [hd'])
  refine ⟨q,P.blend Q ht ht',?_, P.blend_ends Q ht ht' hp' hz',?_⟩
  · have h : mix (val start) (val s.stop) t = d := by
      unfold mix t
      field_simp
      ring
    rw [← h]
    exact P.blend_fits Q ht ht' hp hz
  · apply hpays _ hq t ht ht'
    constructor <;> simp only [Plan.blend,hT.p,hT.q,hT.a,hT.c,hU.p,hU.q,hU.a,hU.c]

lemma segments_ready {i start last : ℕ} {ss : List Span} {d : ℝ} (hi : i < 400)
    (hp : ∀ s ∈ ss, Pays s.o s.lo s.hi) (h : segments i last start ss = true) (hd : val start ≤ d) (hd' : d < val last) :
    Ready i d := by
  induction ss generalizing start with
  | nil =>
    simp only [segments, decide_eq_true_eq] at h
    exact False.elim ((not_le.mpr hd') ((val_le h).trans hd))
  | cons s ss ih =>
    simp only [segments,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hs,ho⟩,ha⟩,hb⟩,hrest⟩ := h
    rcases le_total d (val s.stop) with he|he
    · exact span_ready hi hs ho ha hb (hp s (by simp)) hd he
    · exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hrest he


theorem cover_block (b : Block) (hi' : b.i < 200) (ho : b.ok = true)
    (paid : ∀ o x y, b.uses o x y → Pays o x y) {d : ℝ}
    (hd : 1 - exp (-slope b.i) ≤ d) : Ready b.i d ∨ Ready (399-b.i) (1-d) := by
  have hbi : b.i < 400 := by omega
  unfold Block.ok at ho
  obtain ⟨hred,hlane⟩ := (Bool.and_eq_true _ _).mp ho
  obtain ⟨hdr,hr⟩ := Outer.sound hbi ((Bool.and_eq_true _ _).mp hred).2 (paid _ _ _ (.inl ⟨rfl,rfl,rfl⟩))
  cases he : b.lane with
  | low cap =>
    rw [he] at hlane
    obtain ⟨hu,h⟩ := (Bool.and_eq_true _ _).mp hlane
    exact Or.inl (hr _ ((slope_test hbi hdr hu (of_decide_eq_true h)).le.trans hd))
  | high a spans =>
    rw [he] at hlane
    obtain ⟨ha,h⟩ := (Bool.and_eq_true _ _).mp hlane
    obtain ⟨hdb,hb⟩ := Outer.sound (by omega : 399-b.i < 400) ha
      (paid _ _ _ (.inr (by rw [he]; exact Or.inl ⟨rfl,rfl,rfl⟩)))
    rcases le_or_gt (val b.red.d) d with hr'|hr'
    · exact Or.inl (hr _ hr')
    rcases le_or_gt (val a.d) (1-d) with hb'|hb'
    · exact Or.inr (hb _ hb')
    refine Or.inl (segments_ready hbi (fun sp hsp => paid _ _ _ (.inr (by
      rw [he]; exact Or.inr ⟨sp,hsp,rfl,rfl,rfl⟩))) h ?_ hr')
    rw [val_sub hdb.le, val_S]
    linarith

end Subthree.Grid
