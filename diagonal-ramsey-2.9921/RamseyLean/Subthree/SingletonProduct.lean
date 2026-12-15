import Subthree.SingleUpdate

/-! A table supported only on singletons gives the ordinary product of the entries. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

variable [Fintype A]

lemma missing_slot {i : A} (hi : i ∈ S) (hz : ∀ B, i ∈ B → β B = 0) : series β S = 0 := by
  rw [series,coeff_eq]
  apply sum_eq_zero
  intro R _
  split
  · next h =>
    obtain ⟨B,hb,hi⟩ := mem_covered.mp (h.2.symm ▸ hi : i ∈ covered R)
    exact prod_eq_zero hb (hz B hi)
  · rfl

lemma series_singletons (h : ∀ B, β B ≠ 0 → ∃ i, B = {i}) (S : Finset A) :
    series β S = ∏ i ∈ S, β {i} := by
  induction S using Finset.induction_on with
  | empty => rw [series,coeff_empty,prod_empty]
  | @insert i S hi ih =>
    let γ := fun B : Finset A => if B = {i} then 0 else β B
    have hm : series γ (insert i S) = 0 := by
      apply missing_slot (mem_insert_self _ _)
      intro B hb
      by_cases he : β B = 0
      · simp [γ,he]
      · obtain ⟨j,rfl⟩ := h B he
        obtain rfl := mem_singleton.mp hb
        simp [γ]
    have hc := series_change (γ := γ) (β := β) (singleton_nonempty i)
      (fun B hne => ite_eq_right hne)
    have ht : ({i} : Finset A) ⊆ insert i S := singleton_subset_iff.mpr (mem_insert_self _ _)
    rw [hc,ite_eq_left ht,sdiff_singleton_eq_erase,erase_insert hi,ih,
      show γ {i} = 0 by simp [γ],zero_sub,neg_mul,← sub_eq_add_neg] at hm
    rw [prod_insert hi]
    exact sub_eq_zero.mp hm

end Slots

end Subthree.Frob
