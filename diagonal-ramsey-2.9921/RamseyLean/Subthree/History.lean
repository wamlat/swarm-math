import Subthree.Score

/-! Disjoint labelled copies, open neighbourhoods and arbitrary finite
histories. Y and Z are the two surviving label sets. Their intersection
is the row domain. -/
noncomputable section
namespace Subthree
open Overlaps Real Finset Filter
open Overlaps.Cert (Seed allowed)
variable {V : Type} [Fintype V] [DecidableEq V]
  {s : Setting} {P : Plan s} {C : Colour V}
  {W Y Z Y' Z' : Finset V} {i j r t : ℕ}

def copies (C : Colour V) : Colour (Fin 3 × V) where
  edge a b := if a.2 = b.2 then decide (a.1 = 2 ∨ b.1 = 2) else C.edge a.2 b.2
  symm a b := by simp only [eq_comm (a := a.2) (b := b.2),C.symm a.2 b.2,or_comm (a := a.1 = 2)]

omit [Fintype V] in
theorem copy_edge (C : Colour V) (x y : V) (c : Bool) :
    (copies C).Adj c (0,x) (if c then 1 else 2,y) ↔ C.Adj c x y := by
  cases c <;> by_cases h : x = y <;> simp [Colour.Adj,copies,h]

omit [Fintype V] in
lemma copy_avoid {c : Bool} (h : C.Avoid c W i) :
    (copies C).Avoid c (univ ×ˢ W) (3*i) := by
  intro X hx hm
  let f := fun a : Fin 3 => (X.filter fun v => v.1 = a)
  have bound (a) : (f a).card < i := by
    rw [← card_image_of_injOn (f := Prod.snd) (s := f a) (by
      intro v hv w hw he
      exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) he)]
    apply h
    · intro x hx'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx'
      exact (mem_product.mp (hx (mem_filter.mp hv).1)).2
    · intro x hx' y hy' hne
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx'
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy'
      have he := hm v (mem_filter.mp hv).1 w (mem_filter.mp hw).1
        (fun eq => hne (congrArg Prod.snd eq))
      simpa only [copies,hne,↓reduceIte] using he
  have hc : X ⊆ univ.biUnion f := fun v hv =>
    mem_biUnion.mpr ⟨v.1,mem_univ _,mem_filter.mpr ⟨hv,rfl⟩⟩
  apply ((card_le_card hc).trans card_biUnion_le).trans_lt
  simpa using sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 3))) univ_nonempty
    (fun a _ => bound a)

omit [Fintype V] in
theorem copies_bad (h : C.Bad W i j) :
    (copies C).Bad (univ ×ˢ W) (3*i) (3*j) := ⟨copy_avoid h.1,copy_avoid h.2⟩

/-- r red and t blue pivots in any order. -/
inductive Walk (C : Colour V) : Finset V → Finset V → Finset V → Finset V → ℕ → ℕ → Prop
  | stop (Y Z : Finset V) : Walk C Y Z Y Z 0 0
  | red {Y Z Y' Z' : Finset V} {r t : ℕ} {v : V} : v ∈ Y → v ∈ Z →
      Walk C (C.cut Y true v) Z Y' Z' r t → Walk C Y Z Y' Z' (r+1) t
  | blue {Y Z Y' Z' : Finset V} {r t : ℕ} {v : V} : v ∈ Y → v ∈ Z →
      Walk C Y (C.cut Z false v) Y' Z' r t → Walk C Y Z Y' Z' r (t+1)

omit [Fintype V] in
lemma Walk.shrink (p : Walk C Y Z Y' Z' r t) :
    Y' ⊆ Y ∧ Z' ⊆ Z := by
  induction p with
  | stop => exact ⟨Subset.rfl,Subset.rfl⟩
  | red _ _ _ ih => exact ⟨ih.1.trans (C.cut_sub _ _ _),ih.2⟩
  | blue _ _ _ ih => exact ⟨ih.1,ih.2.trans (C.cut_sub _ _ _)⟩

omit [Fintype V] in
lemma Walk.remaining {k l : ℕ} (p : Walk C Y Z Y' Z' r t)
    (hy : C.Bad Y i l) (hz : C.Bad Z k j) :
    r < i ∧ t < j ∧ C.Bad Y' (i-r) l ∧ C.Bad Z' k (j-t) := by
  induction p generalizing i j with
  | stop => exact ⟨hy.1.pos,hz.2.pos,hy,hz⟩
  | red hv _ _ ih =>
    obtain ⟨hr,ht,h1,h2⟩ := ih (hy.red hv) hz
    exact ⟨by omega,ht,by rw [Nat.add_comm _ 1,← Nat.sub_sub];exact h1,h2⟩
  | blue _ hv _ ih =>
    obtain ⟨hr,ht,h1,h2⟩ := ih hy (hz.blue hv)
    exact ⟨hr,by omega,h1,by rw [Nat.add_comm _ 1,← Nat.sub_sub];exact h2⟩

namespace Scale
variable (K : Scale P) (C : Colour V) (Y Z : Finset V) (a b : Seed V)

/-- This comparison permits arbitrary reoptimization after the last pivot. -/
def Priced : Prop := ∀ Y' Z' r t, Walk C Y Z Y' Z' r t →
    ∀ a' b', allowed Y' K.r a' → allowed Z' K.b b' →
      K.obj C Y' Z' a' b' ≤ K.obj C Y Z a b * exp (-(P.a*r+P.c*t)/s.w)

end Scale
end Subthree
