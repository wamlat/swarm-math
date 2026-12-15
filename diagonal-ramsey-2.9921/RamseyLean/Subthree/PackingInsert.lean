import Subthree.SlotPacking

/-! Removing one block leaves exactly a packing of the remaining slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

lemma fits_insert (hb : B ∉ R) :
    Fits S (insert B R) ↔ (B.Nonempty ∧ B ⊆ S) ∧ Fits (S \ B) R := by
  constructor
  · intro h
    refine ⟨⟨h.valid B (mem_insert_self _ _),h.subset (mem_insert_self _ _)⟩,
      fun C hc => h.valid C (mem_insert_of_mem hc),?_,?_⟩
    · exact fun _ hc _ hd => h.blocks (mem_insert_of_mem hc) (mem_insert_of_mem hd)
    · intro i hi
      obtain ⟨C,hc,hi⟩ := mem_covered.mp hi
      have hC : C ∈ insert B R := mem_insert_of_mem hc
      have he : C ≠ B := by rintro rfl; exact hb hc
      exact mem_sdiff.mpr ⟨h.subset hC hi,
        disjoint_left.mp (h.blocks hC (mem_insert_self _ _) he) hi⟩
  · rintro ⟨⟨hn,hs⟩,h⟩
    refine ⟨?_,?_,?_⟩
    · intro C hc
      rcases mem_insert.mp hc with rfl|hc
      · exact hn
      · exact h.valid C hc
    · rw [coe_insert,Set.pairwiseDisjoint_insert]
      exact ⟨h.disjoint,fun C hc _ => (subset_sdiff.mp (h.subset hc)).2.symm⟩
    · rw [covered_insert,union_subset_iff]
      exact ⟨hs,h.inside.trans sdiff_subset⟩

lemma remove_union (S B C : Finset A) : S \ (B ∪ C) = (S \ B) \ C := by
  ext i
  simp [and_assoc]

lemma remove_comm (S B C : Finset A) : (S \ B) \ C = (S \ C) \ B := by
  rw [← remove_union,union_comm,remove_union]

end Slots

end Subthree.Frob
