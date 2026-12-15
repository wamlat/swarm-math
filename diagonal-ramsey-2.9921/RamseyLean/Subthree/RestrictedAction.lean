import Subthree.PackingRemainder

/-! Changing only a chosen set of blocks restricts the product expansion to that set. -/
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

def mask (P : Finset (Finset A)) (β : Finset A → ℝ) (B : Finset A) :=
  if B ∈ P then β B else 0

lemma act_mask (P : Finset (Finset A)) (β f : Finset A → ℝ) :
    act (mask P β) univ f = act β P f := by
  have he : act (mask P β) P f = act β P f :=
    act_congr (fun B hb => ite_eq_left hb) f
  rw [← he]
  funext S
  symm
  apply sum_subset (fun R _ => mem_powerset.mpr (subset_univ R))
  intro R _ h
  have hn : ¬ R ⊆ P := fun hr => h (mem_powerset.mpr hr)
  obtain ⟨B,hb,hp⟩ := Finset.not_subset.mp hn
  have hz : ∏ C ∈ R, mask P β C = 0 := prod_eq_zero hb (ite_eq_right hp)
  simp [summand,hz]

lemma series_mask (P : Finset (Finset A)) (β γ : Finset A → ℝ) :
    series (mask P β+γ) = act β P (series γ) := by
  rw [series,coeff,act_add,act_mask]
  rfl

lemma restrict_packs (D : Finset A) (i : A) (k : Bool) (β f : Finset A → ℝ) :
    act β (colored D i k) f univ =
      f univ + ∑ R ∈ packs D i k, (∏ B ∈ R, β B) * f (covered R)ᶜ := by
  rw [act,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset _)),summand_empty]
  congr 1
  symm
  refine Eq.trans (b := ∑ R ∈ packs D i k, summand β f univ R) ?_ ?_
  · apply sum_congr rfl
    intro R hr
    rw [summand,ite_eq_left (mem_packs.mp hr).2.2]
    rfl
  · apply sum_subset
    · intro R hr
      obtain ⟨hu,hn,_⟩ := mem_packs.mp hr
      exact mem_erase.mpr ⟨hn.ne_empty,mem_powerset.mpr hu⟩
    · intro R hr hn
      obtain ⟨he,hp⟩ := mem_erase.mp hr
      exact ite_eq_right (fun hf => hn (mem_filter.mpr ⟨hp,nonempty_iff_ne_empty.mpr he,hf⟩))

end Slots

end Subthree.Frob
