import Subthree.PathBoxProduct

/-! Selecting points by any mark test is the same as restricting all the coordinates of the tuple. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}

def every (k : ℕ) (S : Set Space) : Set (Fin k → Space) := Set.univ.pi fun _ => S

lemma every_meas (k : ℕ) (hs : MeasurableSet S) : MeasurableSet (every k S) :=
  MeasurableSet.univ_pi fun _ => hs

lemma Paths.choices_filter (D : Paths Ω) (r k : ℕ) (S : Set Space) (ω : Ω) :
    choices (D.members r S ω) k =
      (choices (D.members r Set.univ ω) k).filter fun a => D.atRow ω ∘ a ∈ every k S := by
  ext a
  simp only [mem_filter,mem_choices,D.mem_members,Set.mem_inter_iff,Set.mem_univ,
    every,Set.mem_univ_pi,Function.comp_apply,atRow,and_true,forall_and]
  tauto

lemma Paths.addUp_filter (D : Paths Ω) (r k : ℕ) (S : Set Space)
    (f : Ω × (Fin k → Space) → ℝ≥0∞) (ω : Ω) :
    D.addUp r S k f ω =
      D.addUp r Set.univ k ((Prod.snd ⁻¹' every k S).indicator f) ω := by
  unfold addUp
  rw [D.choices_filter r k S ω,sum_filter]
  apply sum_congr rfl
  intro a _
  simp only [Set.indicator,Set.mem_preimage]

end Subthree.Frob.Prefix
