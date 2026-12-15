import Subthree.RunChoiceLimit

/-! A section on complete paths is tested by the two finite records containing the size and the extended tags. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}

lemma Paths.section_read (D : Paths Ω) (s r : ℕ) (A : Set (Fin k → Mark r)) (ω : Ω) :
    D.marked s ((heads r) ⁻¹' A) ω =
      markedChoices (range (D.data ω s).size) (D.data ω r).entry A := by
  apply filter_congr
  intro a _
  have he : heads r (D.atRow ω ∘ a) = (D.data ω r).entry ∘ a :=
    funext fun l => D.cut_track r (a l) ω
  exact Set.mem_preimage.trans (he ▸ Iff.rfl)

end Subthree.Frob.Prefix
