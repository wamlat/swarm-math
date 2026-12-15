import Subthree.PathTallies

/-! A finite measure records each selected tuple together with the entire outcome, once per assignment. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}

def Paths.atoms (D : Paths Ω) (r : ℕ) (S : Set Space) (k : ℕ) (ω : Ω) :
    Measure (Ω × (Fin k → Space)) :=
  ∑ a ∈ choices (D.members r S ω) k, Measure.dirac (ω,D.atRow ω ∘ a)

lemma Paths.atoms_meas (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S) (k : ℕ) :
    Measurable (D.atoms r S k) := by
  apply Measure.measurable_of_measurable_coe
  intro T ht
  simp only [atoms,Measure.finsetSum_apply]
  apply measurable_by_cases (D.members_event r hs)
    (f := fun t ω => ∑ a ∈ choices t k, Measure.dirac (ω,D.atRow ω ∘ a) T)
  intro t
  apply Finset.measurable_sum
  intro a _
  exact (Measure.measurable_coe ht).comp
    (Measure.measurable_dirac.comp (measurable_id.prodMk (D.positions_meas a)))

def Paths.joint (D : Paths Ω) (r : ℕ) (S : Set Space) (k : ℕ) (P : Measure Ω) :=
  P.bind (D.atoms r S k)

lemma Paths.joint_meas (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S) (k : ℕ) :
    Measurable (D.joint r S k) := by
  apply Measure.measurable_of_measurable_coe
  intro T ht
  have he := D.atoms_meas r hs k
  simp only [joint,Measure.bind_apply ht he.aemeasurable]
  exact Measure.measurable_lintegral ((Measure.measurable_coe ht).comp he)

end Subthree.Frob.Prefix
