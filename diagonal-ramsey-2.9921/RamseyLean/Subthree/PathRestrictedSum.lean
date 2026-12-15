import Subthree.RunGraphApproximation

/-! Sum a real-valued function over a window and a measurable event of tuple marks, preserving repeated occurrences. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S : Set Space} {B : Set (Fin k → Space)}
  {f : Ω × (Fin k → Space) → ℝ}

def Paths.realSum (D : Paths Ω) (r : ℕ) (S : Set Space) (B : Set (Fin k → Space))
    (f : Ω × (Fin k → Space) → ℝ) (ω : Ω) :=
  ∑ a ∈ D.marked r (every k S ∩ B) ω, f (ω,D.atRow ω ∘ a)

lemma Paths.realSum_meas (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S)
    (hb : MeasurableSet B) (hf : Measurable f) :
    Measurable (D.realSum r S B f) := by
  apply measurable_by_cases (D.marked_event r ((every_meas k hs).inter hb))
    (f := fun t ω => ∑ a ∈ t, f (ω,D.atRow ω ∘ a))
  exact fun _ => Finset.measurable_sum _ fun a _ =>
    hf.comp (measurable_id.prodMk (D.positions_meas a))

lemma Paths.realSum_nn (D : Paths Ω) (r : ℕ) (S : Set Space) (B : Set (Fin k → Space))
    (hn : ∀ x, 0 ≤ f x) (ω : Ω) : 0 ≤ D.realSum r S B f ω :=
  sum_nonneg fun _ _ => hn _

end Subthree.Frob.Prefix
