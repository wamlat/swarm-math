module

public import Overlaps.Polygon

/-! Selecting the incident slope for a one-vertex change, including a
step which crosses a knot. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert
open Bounds Real

structure Anchor (k l i : ℕ) (g : ℝ) : Prop where
  atPoint : ∃ l' : ℕ, core k l' i ∧ l' ≤ l ∧ l ≤ l'+1 ∧
    line i k l' + slope i * ((l:ℝ)-l') ≤ g

lemma core.anchor {k l i : ℕ} (h : core k l i) : Anchor k l i (line i k l) :=
  ⟨l,h,le_rfl,by omega,by simp⟩

lemma jump (k l i : ℕ) :
    line (i+1) k l - line i k l =
      offset (i+1) k l * (F (i+1+1) - F (i+1) - (F (i+1) - F i)) := by
  unfold line offset
  push_cast
  ring

lemma at_first {k l : ℕ} (h : 400*l < 4*(k+l)) : firstLine k l ≤ line 4 k l := by
  have ht : 400*(l:ℝ) < 4*((k:ℝ)+l) := by exact_mod_cast h
  have hv : F 4 = (56001535355:ℝ)/10^12 := by rw [F_knot (by decide) (by decide)];rfl
  have hv' : F 5 = (64851311936:ℝ)/10^12 := by rw [F_knot (by decide) (by decide)];rfl
  unfold firstLine line offset
  rw [F_zero,hv,show 4+1=(5:ℕ) from rfl,hv']
  unfold firstKnot
  push_cast
  linarith only [ht]

theorem slope_selection {k l i : ℕ} (h : core k l i) (hl : 0 < l) (hn : 401 ≤ k+l) :
    ∃ g' : ℝ, Track k (l-1) g' ∧
      ∃ j, Anchor k l j (line i k l) ∧ slope j ≤ line i k l - g' := by
  obtain ⟨hi,hi',h1,h2⟩ := h
  have hcore : core k l i := ⟨hi,hi',h1,h2⟩
  have hmul (a : ℕ) : a*(k+l) = a*(k+(l-1))+a := by
    rw [show k+l = k+(l-1)+1 by omega,Nat.mul_add,Nat.mul_one]
  have hu : 400*(l-1) ≤ (i+1)*(k+(l-1)) := by rw [hmul] at h2; omega
  rcases le_or_gt (i*(k+(l-1))) (400*(l-1)) with hp|hp
  · exact ⟨_,Or.inr ⟨i,⟨hi,hi',hp,hu⟩,rfl⟩,i,hcore.anchor,(line_step hl i k).symm.le⟩
  rcases hi.eq_or_lt with rfl|hi
  · refine ⟨firstLine k (l-1),Or.inl ⟨by omega,rfl⟩,4,hcore.anchor,?_⟩
    rw [← line_step hl 4 k]
    exact sub_le_sub_left (at_first hp) _
  cases i with
  | zero => omega
  | succ j =>
    have hprev : core k (l-1) j := by
      rw [hmul, Nat.add_mul, one_mul] at h1
      exact ⟨by omega,by omega,by omega,hp.le⟩
    refine ⟨line j k (l-1),Or.inr ⟨j,hprev,rfl⟩,?_⟩
    rcases le_or_gt (slope (j+1)) (line (j+1) k l - line j k (l-1)) with hgood|hbad
    · exact ⟨j+1,hcore.anchor,hgood⟩
    have hneg : offset (j+1) k (l-1) < 0 := by
      unfold offset
      exact sub_neg.mpr (by exact_mod_cast hp)
    have hd : line (j+1) k (l-1) - line j k (l-1) < 0 := by
      linarith only [line_step hl (j+1) k,hbad]
    rw [jump] at hd
    have he : 0 < F (j+1+1) - F (j+1) - (F (j+1) - F j) := by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hneg.le hh)) hd
    have hj : line j k l ≤ line (j+1) k l := sub_nonneg.mp
      ((jump k l j).symm ▸ mul_nonneg hcore.offset_range.1 he.le)
    have hs : slope j ≤ line (j+1) k l - line j k (l-1) := by
      linarith only [hj,line_step hl j k]
    refine ⟨j,⟨l-1,hprev,by omega,by omega,?_⟩,hs⟩
    rw [Nat.cast_sub hl,Nat.cast_one]
    linarith only [hs]

end Overlaps.Cert
