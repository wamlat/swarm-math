import Subthree.MeckeRemoval

/-! Selecting the entire window lists each position exactly once. Any shorter selection then factors through that list. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {m : ℕ} {I : Type} {A : Finset I} {e : Fin m → I}

lemma choice_onto (he : e ∈ choices A m) (hc : A.card = m) :
    ∀ i ∈ A, ∃ j, e j = i := by
  obtain ⟨ha,hi⟩ := mem_choices.mp he
  let g := fun j => (⟨e j,ha j⟩ : ↥A)
  have hg : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun _ _ h => hi (congrArg Subtype.val h),by simp [hc]⟩
  intro i h
  obtain ⟨j,hj⟩ := hg.2 ⟨i,h⟩
  exact ⟨j,congrArg Subtype.val hj⟩

lemma choice_comp (he : e ∈ choices A m) {a : Fin k → Fin m}
    (ha : a ∈ choices univ k) : e ∘ a ∈ choices A k :=
  mem_choices.mpr ⟨fun j => (mem_choices.mp he).1 (a j),
    (mem_choices.mp he).2.comp (mem_choices.mp ha).2⟩

lemma choice_factor (he : e ∈ choices A m) (hc : A.card = m)
    (b : Fin k → I) (hb : b ∈ choices A k) :
    ∃ a ∈ choices univ k, e ∘ a = b := by
  choose a ha using fun j => choice_onto he hc (b j) ((mem_choices.mp hb).1 j)
  refine ⟨a,mem_choices.mpr ⟨fun _ => mem_univ _,?_⟩,funext ha⟩
  exact fun i j hij => (mem_choices.mp hb).2
    ((ha i).symm.trans ((congrArg e hij).trans (ha j)))

end Subthree.Frob.Prefix
