import Subthree.CliqueLargest

/-! A missing-edge class admits no blue clique larger than the positions it could replace. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace ES
variable {V : Type} [Fintype V] [DecidableEq V]
  {C : Colour V} {W Q S Y Z : Finset V} {μ : Weights V}
  {N k : ℕ} {j : Bool} {p a b c d t δ ε : ℝ}

omit [Fintype V] in
lemma Largest.replace (h : Largest C W Q) (hz : Z ⊆ part C W Q S)
    (hm : C.Mono false Z) (hs : S ⊆ Q) : Z.card ≤ S.card := by
  have hd : Disjoint Z (Q \ S) := disjoint_left.mpr fun _ hx hy => (across (hz hx) hy).1 rfl
  have ht : Z ∪ (Q \ S) ⊆ W :=
    union_subset (hz.trans (filter_subset _ _)) (sdiff_subset.trans h.sub)
  have hu : C.Mono false (Z ∪ (Q \ S)) := by
    intro x hx y hy hxy
    rcases mem_union.mp hx with ax|ax <;> rcases mem_union.mp hy with ay|ay
    · exact hm x ax y ay hxy
    · exact (across (hz ax) ay).2
    · rw [C.symm]
      exact (across (hz ay) ax).2
    · exact h.mono x (mem_sdiff.mp ax).1 y (mem_sdiff.mp ay).1 hxy
  have hv := h.bound _ ht hu
  rw [card_union_of_disjoint hd,card_sdiff_of_subset hs] at hv
  omega

omit [Fintype V] in
lemma Largest.part_bad (h : Largest C W Q) (hs : S ⊆ Q) (hb : C.Avoid true W N) :
    C.Bad (part C W Q S) N (S.card + 1) :=
  ⟨hb.sub (filter_subset _ _), fun _ hz hm => Nat.lt_succ_of_le (h.replace hz hm hs)⟩

end ES

end Subthree
