import Subthree.ActionConvolution

/-! In a nontrivial split both parts are nonempty and strictly smaller. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

def cuts (S : Finset A) := (S.powerset.erase ∅).erase S

lemma mem_cuts : B ∈ cuts S ↔ B.Nonempty ∧ B ⊂ S := by
  simp only [cuts,mem_erase,mem_powerset,nonempty_iff_ne_empty,ssubset_iff_subset_ne]
  tauto

lemma cut_left (hb : B ∈ cuts S) : B.Nonempty := (mem_cuts.mp hb).1

lemma cut_sub (hb : B ∈ cuts S) : B ⊆ S := (mem_cuts.mp hb).2.1

lemma cut_right (hb : B ∈ cuts S) : S \ B ∈ cuts S :=
  mem_cuts.mpr ⟨sdiff_nonempty.mpr (mem_cuts.mp hb).2.2,sdiff_ssubset (cut_sub hb) (cut_left hb)⟩

lemma cut_lt (hb : B ∈ cuts S) : B.card < S.card :=
  card_lt_card (mem_cuts.mp hb).2

lemma sum_cuts (hs : S.Nonempty) (f : Finset A → ℝ) :
    ∑ B ∈ S.powerset, f B = f ∅ + f S + ∑ B ∈ cuts S, f B := by
  rw [← add_sum_erase S.powerset f (mem_powerset.mpr (empty_subset S)),
      ← add_sum_erase (S.powerset.erase ∅) f
        (mem_erase.mpr ⟨hs.ne_empty,mem_powerset.mpr Subset.rfl⟩),add_assoc,cuts]

lemma coeff_next (hs : S.Nonempty) (β γ : Finset A → ℝ) (P : Finset (Finset A)) :
    coeff (β+γ) P S = coeff γ P S + coeff β P S +
      ∑ B ∈ cuts S, coeff β P B * coeff γ P (S \ B) := by
  rw [coeff_add,sum_cuts hs,coeff_empty,sdiff_empty,one_mul,show S \ S = ∅ from sdiff_self,coeff_empty,mul_one]

end Slots

end Subthree.Frob
