import Subthree.ProperCuts

/-! The value on the current block enters its coefficient with multiplier one. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

lemma act_restrict (hu : Q ⊆ P)
    (hs : ∀ B : Finset A, B.Nonempty → B ⊆ S → B ∈ Q)
    (β f : Finset A → ℝ) : act β P f S = act β Q f S := by
  symm
  apply sum_subset (fun R hr => mem_powerset.mpr ((mem_powerset.mp hr).trans hu))
  intro R _ hr
  have hn : ¬ Fits S R := by
    intro h
    exact hr (mem_powerset.mpr fun B hb => hs B (h.valid B hb) (h.subset hb))
  simp [summand,hn]

variable [Fintype A]

def series (β : Finset A → ℝ) := coeff β univ

lemma triangular (hs : S.Nonempty) (β : Finset A → ℝ) :
    series β S = coeff β (cuts S) S + β S := by
  have hh : ∀ B : Finset A, B.Nonempty → B ⊆ S → B ∈ insert S (cuts S) := by
    intro B hb hu
    by_cases he : B = S
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert_of_mem (mem_cuts.mpr ⟨hb,Finset.ssubset_iff_subset_ne.mpr ⟨hu,he⟩⟩)
  have hn : S ∉ cuts S := fun h => (Nat.lt_irrefl _) (cut_lt h)
  unfold series coeff
  rw [act_restrict (subset_univ _) hh,act_insert hn,grow,ite_eq_left ⟨hs,Subset.rfl⟩,
    show S \ S = ∅ from sdiff_self]
  rw [show act β (cuts S) base ∅ = 1 from coeff_empty _ _,mul_one]

lemma change_proper (hs : S.Nonempty) (h : ∀ B ∈ cuts S, β B = γ B) :
    series β S - series γ S = β S - γ S := by
  rw [triangular hs,triangular hs,coeff,act_congr h,coeff,add_sub_add_left_eq_sub]

end Slots

end Subthree.Frob
