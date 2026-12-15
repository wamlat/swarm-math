import Subthree.PathPoints

/-! Tally any measurable test over ordered tuples. Joint tests can also see the original outcome. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}

def Paths.addUp (D : Paths Ω) (r : ℕ) (S : Set Space) (k : ℕ)
    (f : Ω × (Fin k → Space) → ℝ≥0∞) (ω : Ω) :=
  ∑ a ∈ choices (D.members r S ω) k, f (ω,D.atRow ω ∘ a)

lemma Paths.addUp_meas (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S)
    {f : Ω × (Fin k → Space) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (D.addUp r S k f) := by
  apply measurable_by_cases (D.members_event r hs)
    (f := fun t ω => ∑ a ∈ choices t k, f (ω,D.atRow ω ∘ a))
  intro t
  exact Finset.measurable_sum _ fun a _ => hf.comp (measurable_id.prodMk (D.positions_meas a))

lemma Paths.addUp_list (D : Paths Ω) (r : ℕ) (S : Set Space) (k : ℕ)
    (f : Ω × (Fin k → Space) → ℝ≥0∞) (ω : Ω) :
    D.addUp r S k f ω =
      ∑ j : Fin (D.tuples r S k ω).length, f (ω,(D.tuples r S k ω).get j) :=
  (listOn_tally _ _ _ (fun y => f (ω,y))).symm

lemma Paths.tally_meas (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S)
    {f : (Fin k → Space) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Ramsey.Tally (D.tuples r S k) f) := by
  have he : Ramsey.Tally (D.tuples r S k) f = D.addUp r S k (f ∘ Prod.snd) :=
    funext fun ω => (D.addUp_list r S k (f ∘ Prod.snd) ω).symm
  rw [he]
  exact D.addUp_meas _ hs (hf.comp measurable_snd)

lemma Paths.points_meas (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S) (k : ℕ)
    (f : (Fin k → Space) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun ω => (((D.points r S ω).tuples k).map f).sum) := by
  have he : (fun ω => (((D.points r S ω).tuples k).map f).sum) =
      Ramsey.Tally (D.tuples r S k) f := by
    funext ω
    rw [Ramsey.Tally.sum]
    exact ((D.perm r S k ω).map f).sum_eq.symm
  rw [he]
  exact D.tally_meas r hs hf

end Subthree.Frob.Prefix
