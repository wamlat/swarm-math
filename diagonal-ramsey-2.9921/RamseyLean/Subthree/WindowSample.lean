import Subthree.WindowSymmetry

/-! The statistic computed on a complete enumeration agrees with the given Poisson window tally. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {m : ℕ} {H : (Fin k → Space) → ℝ≥0∞}

def allTally (H : (Fin k → Space) → ℝ≥0∞) (y : Fin m → Space) :=
  ∑ a ∈ choices (univ : Finset (Fin m)) k, H (y ∘ a)

lemma allTally_meas (m : ℕ) (hH : Measurable H) :
    Measurable (allTally (m := m) H) := by
  apply Finset.measurable_sum
  intro a _
  exact hH.comp (Measurable.of_eval fun j => measurable_pi_apply (a j))

def Paths.population (D : Paths Ω) (r : ℕ) (S : Set Space) (ω : Ω) :=
  (D.members r S ω).card

lemma Paths.population_meas (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S) :
    Measurable (D.population r S) :=
  measurable_by_cases (D.members_event r hs) (f := fun t _ => t.card) fun _ => measurable_const

def Paths.statistic (D : Paths Ω) (r : ℕ) (S : Set Space)
    (H : (Fin k → Space) → ℝ≥0∞) (ω : Ω) :=
  (((D.points r S ω).tuples k).map H).sum

lemma Paths.statistic_meas (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S) (hH : Measurable H) :
    Measurable (D.statistic r S H) := D.points_meas r hs k H hH

lemma Paths.enumeration (D : Paths Ω) (r : ℕ) (S : Set Space) (H : (Fin k → Space) → ℝ≥0∞)
    (ω : Ω) (hm : D.population r S ω = m) {e : Fin m → ℕ}
    (he : e ∈ choices (D.members r S ω) m) :
    allTally H (D.atRow ω ∘ e) = D.statistic r S H ω := by
  rw [statistic,← ((D.perm r S k ω).map H).sum_eq,tuples,listOn_sum]
  exact choice_sum he hm (fun a : Fin k → ℕ => H (D.atRow ω ∘ a))

end Subthree.Frob.Prefix
