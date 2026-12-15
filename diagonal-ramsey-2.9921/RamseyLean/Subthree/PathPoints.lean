import Subthree.PathSelection

/-! Finite point windows of infinite marks, with ordered lists on the original sample space. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}

def Paths.atRow (D : Paths Ω) (ω : Ω) (k : ℕ) := D.track k ω

def Paths.points (D : Paths Ω) (r : ℕ) (S : Set Space) (ω : Ω) : Poisson.Points Space :=
  asPoints (D.members r S ω) (D.atRow ω)

def Paths.tuples (D : Paths Ω) (r : ℕ) (S : Set Space) (k : ℕ) (ω : Ω) :
    List (Fin k → Space) :=
  listOn (D.members r S ω) k (D.atRow ω)

lemma Paths.perm (D : Paths Ω) (r : ℕ) (S : Set Space) (k : ℕ) (ω : Ω) :
    (D.tuples r S k ω).Perm ((D.points r S ω).tuples k) :=
  listOn_perm _ _ _

lemma Paths.growth (D : Paths Ω) (h : r ≤ s) (ht : S ⊆ T) (k : ℕ) (ω : Ω) :
    ∃ l, (D.tuples s T k ω).Perm (D.tuples r S k ω ++ l) :=
  listOn_growth (D.members_mono h ht ω) _ _

lemma Paths.sample_meas (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S)
    (f : Space → ℝ) (hf : Measurable f) :
    Measurable (fun ω => (D.points r S ω).total f) := by
  apply measurable_by_cases (D.members_event r hs)
    (f := fun t ω => (asPoints t (D.atRow ω)).total f)
  intro t
  exact Finset.measurable_sum (f := fun j : Fin t.card => fun ω =>
    f (D.track (t.equivFin.symm j).val ω)) univ fun j _ => hf.comp (D.track_meas _)

lemma Paths.positions_meas (D : Paths Ω) (a : Fin k → ℕ) :
    Measurable (fun ω => D.atRow ω ∘ a) :=
  Measurable.of_eval fun j => D.track_meas (a j)

end Subthree.Frob.Prefix
