module

public import Overlaps.Variation

/-! Symmetric two-colourings, open neighbourhoods and the elementary
Ramsey estimate. Diagonal entries of the colour function are ignored. -/

@[expose] public section
noncomputable section
namespace Overlaps
open Finset Real
variable {V : Type} [Fintype V] [DecidableEq V]

structure Colour (V : Type) where
  edge : V → V → Bool
  symm : ∀ i j, edge i j = edge j i

namespace Colour
variable (C : Colour V)

def swap : Colour V := ⟨fun i j => !(C.edge i j),fun i j => by rw [C.symm]⟩
abbrev Red (i v : V) := C.edge i v = true
abbrev Adj (t : Bool) (i v : V) := i ≠ v ∧ C.edge i v = t

omit [Fintype V] [DecidableEq V] in
lemma comm (t : Bool) (i v : V) : C.Adj t i v ↔ C.Adj t v i := by
  unfold Adj
  rw [ne_comm,C.symm]

def cut (X : Finset V) (t : Bool) (v : V) := X.filter (fun i => C.Adj t i v)

def Mono (t : Bool) (X : Finset V) :=
  ∀ i ∈ X, ∀ j ∈ X, i ≠ j → C.edge i j = t

def Avoid (t : Bool) (W : Finset V) (k : ℕ) :=
  ∀ X ⊆ W, C.Mono t X → X.card < k

def Bad (W : Finset V) (k l : ℕ) := C.Avoid true W k ∧ C.Avoid false W l

variable {C} {X W : Finset V} {t : Bool} {k l : ℕ} {v : V}

omit [Fintype V] [DecidableEq V] in
lemma Bad.swap (h : C.Bad W k l) : C.swap.Bad W l k := by
  constructor
  · intro X hx hm
    apply h.2 X hx
    intro i hi j hj hij
    simpa [Colour.swap] using hm i hi j hj hij
  · intro X hx hm
    apply h.1 X hx
    intro i hi j hj hij
    simpa [Colour.swap] using hm i hi j hj hij

omit [Fintype V] [DecidableEq V] in
lemma Avoid.pos (h : C.Avoid t W k) : 0 < k := by
  simpa using h ∅ (empty_subset W) (by simp [Mono])

omit [Fintype V] [DecidableEq V] in
lemma Avoid.one_lt (h : C.Avoid t W k) (hv : v ∈ W) : 1 < k := by
  simpa using h {v} (singleton_subset_iff.mpr hv) (by simp [Mono])

omit [Fintype V] [DecidableEq V] in
lemma Avoid.sub (h : C.Avoid t W k) (he : X ⊆ W) : C.Avoid t X k :=
  fun Y hy => h Y (hy.trans he)

omit [Fintype V] in
lemma cut_sub (C : Colour V) (W : Finset V) (t : Bool) (v : V) : C.cut W t v ⊆ W :=
  filter_subset _ _

omit [Fintype V] in
lemma Avoid.step (h : C.Avoid t W k) (hv : v ∈ W) : C.Avoid t (C.cut W t v) (k-1) := by
  intro X hX hc
  have ha : ∀ i ∈ X, C.Adj t i v := fun i hi => (mem_filter.mp (hX hi)).2
  have hn : v ∉ X := fun he => (ha v he).1 rfl
  have hi : C.Mono t (insert v X) := by
    intro i h₁ j h₂ hne
    rcases mem_insert.mp h₁ with rfl|hi <;> rcases mem_insert.mp h₂ with rfl|hj
    · contradiction
    · rw [C.symm]; exact (ha _ hj).2
    · exact (ha _ hi).2
    · exact hc _ hi _ hj hne
  have e := h (insert v X) (insert_subset hv (hX.trans (cut_sub _ _ _ _))) hi
  rw [card_insert_of_notMem hn] at e
  omega

omit [Fintype V] in
lemma Bad.red (h : C.Bad W k l) (hv : v ∈ W) : C.Bad (C.cut W true v) (k-1) l :=
  ⟨h.1.step hv, h.2.sub (cut_sub _ _ _ _)⟩

omit [Fintype V] in
lemma Bad.blue (h : C.Bad W k l) (hv : v ∈ W) : C.Bad (C.cut W false v) k (l-1) :=
  ⟨h.1.sub (cut_sub _ _ _ _), h.2.step hv⟩

omit [Fintype V] in
lemma partition (C : Colour V) (hv : v ∈ W) :
    (C.cut W true v).card + (C.cut W false v).card + 1 = W.card := by
  have he : C.cut W true v ∪ C.cut W false v = W.erase v := by
    ext i
    cases hi : C.edge i v <;> simp [cut,Adj,hi,and_comm]
  have hd : Disjoint (C.cut W true v) (C.cut W false v) := by
    rw [disjoint_left]
    intro i h1 h2
    have a := (mem_filter.mp h1).2.2
    have b := (mem_filter.mp h2).2.2
    simp_all
  rw [← card_union_of_disjoint hd,he,card_erase_add_one hv]

omit [Fintype V] in
lemma swap_cut (C : Colour V) (W : Finset V) (v : V) :
    C.swap.cut W true v = C.cut W false v := by
  ext i
  simp [cut,Adj,swap]

omit [Fintype V] in
lemma swap_cut' (C : Colour V) (W : Finset V) (v : V) :
    C.swap.cut W false v = C.cut W true v := by
  ext i
  simp [cut,Adj,swap]

/- The weighted Erdős–Szekeres induction with any fixed colour bias. -/
omit [Fintype V] in
theorem elementary {p : ℝ} (hp : 0 < p) (hp' : p < 1) (h : C.Bad W k l) :
    (W.card:ℝ) + 1 ≤ exp (-(k:ℝ)*log p - (l:ℝ)*log (1-p)) := by
  induction hn : k+l using Nat.strong_induction_on generalizing k l W with
  | h n ih =>
    rcases W.eq_empty_or_nonempty with hw|⟨v,hv⟩
    · rw [hw,card_empty,Nat.cast_zero,zero_add,Real.one_le_exp_iff]
      have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (Real.log_nonpos hp.le hp'.le)
      have h2 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg l)
        (Real.log_nonpos (by linarith : 0 ≤ 1-p) (by linarith : 1-p ≤ 1))
      linarith
    have hk := h.1.one_lt hv
    have hl := h.2.one_lt hv
    have a := ih (k-1+l) (by omega) (h.red hv) rfl
    have b := ih (k+(l-1)) (by omega) (h.blue hv) rfl
    rw [Nat.cast_sub hk.le, Nat.cast_one] at a
    rw [Nat.cast_sub hl.le, Nat.cast_one] at b
    let f := -(k:ℝ)*log p - (l:ℝ)*log (1-p)
    rw [show -((k:ℝ)-1)*log p - (l:ℝ)*log (1-p) = f + log p by unfold f;ring,
        exp_add,exp_log hp] at a
    rw [show -(k:ℝ)*log p - ((l:ℝ)-1)*log (1-p) = f + log (1-p) by unfold f;ring,
        exp_add,exp_log (sub_pos.mpr hp')] at b
    have he : ((C.cut W true v).card:ℝ) + (C.cut W false v).card + 1 = W.card :=
      by exact_mod_cast C.partition hv
    change _ ≤ exp f
    linarith only [he,a,b]

end Colour
end Overlaps
