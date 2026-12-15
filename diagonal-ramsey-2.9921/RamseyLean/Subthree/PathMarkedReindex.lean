import Subthree.RunReportSections

/-! Reindex ordered marked choices by any bijection of the available positions preserving their marks. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {I H : Type}

lemma marked_reindex {E : Type} {S : Finset I} {T : Finset H}
    {p : I → E} {p' : H → E} (B : Set (Fin k → E))
    {e : I → H} (he : Set.BijOn e S T) (hp : ∀ u ∈ S, p u = p' (e u))
    (f : (Fin k → I) → ℝ) (g : (Fin k → H) → ℝ)
    (h : ∀ a, (∀ l, a l ∈ S) → f a = g (e ∘ a)) :
    ∑ a ∈ markedChoices S p B, f a = ∑ a ∈ markedChoices T p' B, g a := by
  have hr (a : Fin k → I) (ha : ∀ l, a l ∈ S) : p ∘ a = p' ∘ (e ∘ a) :=
    funext fun l => hp _ (ha l)
  apply sum_bij (fun a _ => e ∘ a)
  · intro a ha
    obtain ⟨⟨hu,hv⟩,hw⟩ := mem_markedChoices.mp ha
    rw [hr a hu] at hw
    exact mem_markedChoices.mpr ⟨⟨fun l => he.mapsTo (hu l),
      fun i j hij => hv (he.injOn (hu i) (hu j) hij)⟩,hw⟩
  · intro a ha b hb hab
    exact funext fun l => he.injOn ((mem_markedChoices.mp ha).1.1 l)
      ((mem_markedChoices.mp hb).1.1 l) (congrFun hab l)
  · intro b hb
    obtain ⟨⟨hu,hv⟩,hw⟩ := mem_markedChoices.mp hb
    choose a ha hd using fun l => he.surjOn (hu l)
    have heq : e ∘ a = b := funext hd
    refine ⟨a,mem_markedChoices.mpr ⟨⟨ha,?_⟩,?_⟩,heq⟩
    · intro i j hij
      exact hv (by rw [← hd,← hd,hij])
    rwa [hr a ha,heq]
  exact fun a ha => h a (mem_markedChoices.mp ha).1.1

end Subthree.Frob.Prefix
