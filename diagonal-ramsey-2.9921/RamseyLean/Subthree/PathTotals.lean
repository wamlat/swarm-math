import Subthree.PathCounts

/-! Sum a function over a window, reindex by the original positions and integrate against the intensity. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}

def Paths.total {E : Type} [AddCommMonoid E] (D : Paths Ω) (r : ℕ) (S : Set Space)
    (f : Space → E) (ω : Ω) := ∑ i ∈ D.members r S ω, f (D.track i ω)

lemma Paths.points_total (D : Paths Ω) (r : ℕ) (S : Set Space)
    (f : Space → ℝ) (ω : Ω) :
    (D.points r S ω).total f = D.total r S f ω := by
  let t := D.members r S ω
  have he := t.equivFin.symm.sum_comp (fun i => f (D.track i.val ω))
  exact he.trans (sum_coe_sort t (fun i => f (D.track i ω)))

lemma Paths.total_meas {E : Type} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S)
    {f : Space → E} (hf : Measurable f) : Measurable (D.total r S f) := by
  apply measurable_by_cases (D.members_event r hs)
    (f := fun t ω => ∑ i ∈ t, f (D.track i ω))
  exact fun _ => Finset.measurable_sum _ fun i _ => hf.comp (D.track_meas i)

lemma Paths.integrate (D : Paths Ω) (P : Measure Ω) (r : ℕ) (hs : MeasurableSet S)
    {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in visible r ∩ S, f y ∂D.intensity P = ∫⁻ ω, D.total r S f ω ∂P := by
  rw [Set.inter_comm,← Measure.restrict_restrict hs,← lintegral_indicator hs,
    D.integrate_visible P r (hf.indicator hs)]
  apply lintegral_congr
  intro ω
  rw [total,members,sum_filter]
  rfl

end Subthree.Frob.Prefix
