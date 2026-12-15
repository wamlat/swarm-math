import Subthree.RunOverlapPowers

/-! Largest blue cliques and patterns of missing blue edges, including a vertex's own position. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace ES
variable {V : Type} [Fintype V] [DecidableEq V]
  {C : Colour V} {W Q S Y Z : Finset V} {μ : Weights V}
  {N k : ℕ} {j : Bool} {p a b c d t δ ε : ℝ}

structure Largest (C : Colour V) (W Q : Finset V) : Prop where
  sub : Q ⊆ W
  mono : C.Mono false Q
  bound : ∀ Z ⊆ W, C.Mono false Z → Z.card ≤ Q.card

omit [Fintype V] [DecidableEq V] in
lemma largest (C : Colour V) (W : Finset V) : ∃ Q, Largest C W Q := by
  classical
  let A := W.powerset.filter (C.Mono false)
  have he : ∅ ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Colour.Mono]⟩
  obtain ⟨Q,hq,hb⟩ := exists_max_image A Finset.card ⟨_,he⟩
  obtain ⟨hs,hm⟩ := mem_filter.mp hq
  exact ⟨Q,mem_powerset.mp hs,hm,fun Z hz h => hb Z (mem_filter.mpr ⟨mem_powerset.mpr hz,h⟩)⟩

def misses (C : Colour V) (Q : Finset V) (x : V) :=
  Q.filter fun y => ¬ C.Adj false x y

def part (C : Colour V) (W Q S : Finset V) :=
  W.filter fun x => misses C Q x = S

omit [Fintype V] in
lemma misses_sub (C : Colour V) (Q : Finset V) (x : V) : misses C Q x ⊆ Q :=
  filter_subset _ _

omit [Fintype V] in
lemma across {x y : V} (hx : x ∈ part C W Q S) (hy : y ∈ Q \ S) : C.Adj false x y := by
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  by_contra h
  apply hn
  rw [← (mem_filter.mp hx).2]
  exact mem_filter.mpr ⟨hy,h⟩

end ES

end Subthree
