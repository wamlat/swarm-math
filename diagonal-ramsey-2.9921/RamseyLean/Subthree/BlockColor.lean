import Subthree.SingletonProduct

/-! Extend the coloring of singletons by choosing one distinguished slot in the first class. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

variable {D : Finset A} {i j : A} {k : Bool}

def first (D : Finset A) (i : A) (B : Finset A) :=
  B ⊆ D ∨ (i ∈ B ∧ ∃ j, j ∉ D ∧ j ∉ B)

def color (D : Finset A) (i : A) (B : Finset A) := decide (first D i B)

omit [DecidableEq A] in
lemma color_first : color D i B = true ↔ first D i B := by simp [color]

omit [DecidableEq A] in
lemma color_second : color D i B = false ↔ ¬ first D i B := by simp [color]

omit [DecidableEq A] in
lemma color_singleton (hi : i ∈ D) :
    color D i {j} = true ↔ j ∈ D := by
  rw [color_first]
  constructor
  · rintro (h|⟨h,_⟩)
    · exact h (mem_singleton_self _)
    · exact mem_singleton.mp h ▸ hi
  · exact fun hj => .inl (singleton_subset_iff.mpr hj)

omit [DecidableEq A] in
lemma first_contains (h : color D i B = true) (hj : j ∈ B) (hd : j ∉ D) : i ∈ B :=
  ((color_first.mp h).resolve_left (fun hs => hd (hs hj))).1

omit [DecidableEq A] in
lemma second_contains (h : color D i B = false) (hi : i ∈ B) (hd : j ∉ D) : j ∈ B := by
  by_contra hn
  exact color_second.mp h (.inr ⟨hi,j,hd,hn⟩)

end Slots

end Subthree.Frob
