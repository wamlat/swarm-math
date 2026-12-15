import Subthree.MeckeEvaluation

/-! The finite sum of point masses on each window is consistent under restriction. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}

def Paths.cloud (D : Paths Ω) (s : ℕ) (ω : Ω) :=
  ∑ i ∈ range (D.data ω s).size, Measure.dirac (D.track i ω)

lemma Paths.cloud_finite (D : Paths Ω) (s : ℕ) (ω : Ω) : IsFiniteMeasure (D.cloud s ω) := by
  unfold cloud
  infer_instance

lemma Paths.cloud_apply (D : Paths Ω) (s : ℕ) (ω : Ω) (hs : MeasurableSet S) :
    D.cloud s ω S = ∑ i ∈ range (D.data ω s).size, S.indicator 1 (D.track i ω) := by
  simp only [cloud,Measure.finsetSum_apply,Measure.dirac_apply' _ hs]

lemma Paths.cloud_meas (D : Paths Ω) (s : ℕ) : Measurable (D.cloud s) := by
  apply Measure.measurable_of_measurable_coe
  intro B hb
  simp only [cloud_apply D s _ hb]
  simp_rw [← D.members_all]
  apply measurable_by_cases (D.members_event s MeasurableSet.univ)
    (f := fun t ω => ∑ i ∈ t, B.indicator (1 : Space → ℝ≥0∞) (D.track i ω))
  intro t
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator hb).comp (D.track_meas i)

lemma Paths.cloud_compat (D : Paths Ω) (h : r ≤ s) (ω : Ω) :
    D.cloud r ω = (D.cloud s ω).restrict (visible r) := by
  apply Measure.ext
  intro B hb
  rw [Measure.restrict_apply hb,D.cloud_apply r ω hb,D.cloud_apply s ω (hb.inter (visible_meas r))]
  have he : range (D.data ω r).size =
      (range (D.data ω s).size).filter (fun i => D.track i ω ∈ visible r) := by
    ext i
    rw [mem_filter,D.visible_iff,mem_range,mem_range,and_iff_right_of_imp]
    exact fun hi => hi.trans_le (D.size_mono ω h)
  rw [he,sum_filter]
  exact sum_congr rfl fun i _ => by
    by_cases hi : D.track i ω ∈ visible r <;> simp [Set.indicator,hi]

end Subthree.Frob.Prefix
