module

public import Overlaps.Coverage
public import Overlaps.Abundance
public import Overlaps.Entropy

/-! The homogeneous polygon. We allow either incident segment at a knot. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert
open Bounds Real

def core (k l i : ℕ) :=
  4 ≤ i ∧ i < 200 ∧ i*(k+l) ≤ 400*l ∧ 400*l ≤ (i+1)*(k+l)

def offset (i k l : ℕ) : ℝ := 400*l - i*((k:ℝ)+l)

def line (i k l : ℕ) :=
  ((k:ℝ)+l)*F i + offset i k l * (F (i+1)-F i)

def firstLine (k l : ℕ) :=
  ((k:ℝ)+l)*F 0 + (100:ℝ)*l*(F 4-F 0)

def Track (k l : ℕ) (g : ℝ) :=
  (100*l ≤ k+l ∧ g = firstLine k l) ∨ ∃ i, core k l i ∧ g = line i k l

lemma find_core {k l : ℕ} (hl : l ≤ k) (hn : 0 < k+l) (he : k+l ≤ 100*l) :
    ∃ i, core k l i := by
  let i := min (400*l/(k+l)) 199
  have ha : 4 ≤ 400*l/(k+l) := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have hb : 400*l ≤ (400*l/(k+l)+1)*(k+l) := by
    have h := Nat.mod_lt (400*l) hn
    have h' := Nat.mod_add_div (400*l) (k+l)
    rw [Nat.add_mul,one_mul,Nat.mul_comm (400*l/(k+l))]
    omega
  refine ⟨i, by unfold i; omega, by unfold i; omega,
    (Nat.le_div_iff_mul_le hn).mp (min_le_left _ _), ?_⟩
  unfold i
  rcases min_choice (400*l/(k+l)) 199 with h|h <;> rw [h]
  · exact hb
  · omega

lemma track_exists {k l : ℕ} (hl : l ≤ k) : ∃ g, Track k l g := by
  rcases le_or_gt (100*l) (k+l) with h|h
  · exact ⟨_,.inl ⟨h,rfl⟩⟩
  obtain ⟨i,hi⟩ := find_core hl (by omega) h.le
  exact ⟨_,.inr ⟨i,hi,rfl⟩⟩

lemma F_knot {i : ℕ} (h : 4 ≤ i) (h' : i ≤ 396) : F i = knot i := by
  have h0 : ¬ (i = 0 ∨ i = 400) := by omega
  rw [F,ordinate,ite_eq_right h0]
  unfold val knot
  norm_num [S]

lemma F_zero : F 0 = firstKnot := by
  norm_num [F,val,ordinate,S,firstKnot]

lemma F_symm {i : ℕ} (hi : i ≤ 400) : F (400-i) = F i := by
  unfold F ordinate level
  rw [show 400-(400-i) = i by omega,min_comm]
  simp only [show (400-i = 0 ∨ 400-i = 400) ↔
    (i = 0 ∨ i = 400) by omega]

lemma x_symm {i : ℕ} (hi : i ≤ 400) : x (400-i) = 1-x i := by
  unfold x coordinate
  rw [Nat.cast_sub hi]
  push_cast
  ring

lemma supports.swap {u a b : ℝ} (h : supports u a b) : supports u b a := by
  intro j hj
  rw [indices_iff] at hj
  have h400 : j ≤ 400 := by omega
  have ha := h (400-j) (indices_iff.mpr (by omega))
  rw [F_symm h400,x_symm h400] at ha
  linarith only [ha]

lemma core.offset_range {k l i : ℕ} (h : core k l i) :
    0 ≤ offset i k l ∧ offset i k l ≤ (k:ℝ)+l := by
  have h1 : (i:ℝ)*((k:ℝ)+l) ≤ 400*l := by exact_mod_cast h.2.2.1
  have h2 : 400*(l:ℝ) ≤ ((i:ℝ)+1)*((k:ℝ)+l) := by exact_mod_cast h.2.2.2
  unfold offset
  constructor <;> linarith only [h1,h2]

lemma core.coords {k l i : ℕ} (h : core k l i) (hn : 0 < (k:ℝ)+l) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ((k:ℝ)+l)*mix (x i) (x (i+1)) t = l ∧
      ((k:ℝ)+l)*mix (F i) (F (i+1)) t = line i k l := by
  obtain ⟨a,b⟩ := h.offset_range
  refine ⟨offset i k l / (k+l),div_nonneg a hn.le,(div_le_one hn).mpr b,?_,?_⟩
  · unfold x coordinate mix offset
    push_cast
    field_simp
    ring
  · unfold mix line
    field_simp
    ring

lemma Track.support {k l : ℕ} {g u a b : ℝ} (h : Track k l g) (hab : supports u a b) :
    u*g ≤ a*l + b*k := by
  rcases h with ⟨hl,rfl⟩|⟨i,h,rfl⟩
  · have h0 := hab 0 (indices_iff.mpr (by omega))
    have h4 := hab 4 (indices_iff.mpr (by omega))
    have hs : 100*(l:ℝ) ≤ (k:ℝ)+l := by exact_mod_cast hl
    unfold x coordinate at h0 h4
    norm_num at h0 h4
    unfold firstLine
    linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hs),
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg l)]
  · have hi := h.1
    have hi' := h.2.1
    have h1 := hab i (indices_iff.mpr (by omega))
    have h2 := hab (i+1) (indices_iff.mpr (by omega))
    have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h.offset_range.2)
    have h4 := mul_le_mul_of_nonneg_left h2 h.offset_range.1
    unfold x coordinate offset at h3 h4
    push_cast at h3 h4
    unfold line offset
    linarith only [h3,h4]

lemma Track.nn {k l : ℕ} {g : ℝ} (h : Track k l g) : 0 ≤ g := by
  have hf (j : ℕ) : 0 ≤ F j := val_nonneg _
  rcases h with ⟨hl,rfl⟩|⟨i,h,rfl⟩
  · have hs : 100*(l:ℝ) ≤ (k:ℝ)+l := by exact_mod_cast hl
    unfold firstLine
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (hf 0),mul_nonneg (Nat.cast_nonneg l) (hf 4)]
  · unfold line
    linarith only [mul_nonneg (sub_nonneg.mpr h.offset_range.2) (hf i),
      mul_nonneg h.offset_range.1 (hf (i+1))]

lemma line_step {l : ℕ} (hl : 0 < l) (i k : ℕ) :
    line i k l - line i k (l-1) = slope i := by
  unfold line offset slope
  rw [Nat.cast_sub hl,Nat.cast_one]
  ring

lemma reflected_inside {s : Setting} {P : Plan s} {i : ℕ} (hi : i < 200) (h : P.ends (399-i))
    {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 < P.slack (1-mix (x i) (x (i+1)) v) (mix (F i) (F (i+1)) v) := by
  have he := P.inside h (sub_nonneg.mpr hv') (show 1-v ≤ 1 by linarith)
  rw [show 399-i+1 = 400-i by omega,show 399-i = 400-(i+1) by omega,
    x_symm (by omega : i+1 ≤ 400),x_symm (by omega : i ≤ 400),
    F_symm (by omega : i+1 ≤ 400),F_symm (by omega : i ≤ 400)] at he
  rw [show 1-mix (x i) (x (i+1)) v = mix (1-x (i+1)) (1-x i) (1-v) by unfold mix;ring,
      show mix (F i) (F (i+1)) v = mix (F (i+1)) (F i) (1-v) by unfold mix;ring]
  exact he

end Overlaps.Cert
