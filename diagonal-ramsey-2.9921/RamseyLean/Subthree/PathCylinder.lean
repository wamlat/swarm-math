import Subthree.PathLaw

/-! Cylinder counts and the intensity of a single nonzero mark prefix. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}

def cylinder (a : Mark r) : Set Space := {y | cut r y = a}

lemma cylinder_meas (a : Mark r) : MeasurableSet (cylinder a) :=
  cut_meas r (measurableSet_singleton a)

lemma cylinder_visible {a : Mark r} (ha : a ≠ 0) : cylinder a ⊆ visible r :=
  fun _ he hz => ha (he.symm.trans hz)

lemma Paths.cylinder_sum (D : Paths Ω) (a : Mark r) (ω : Ω) :
    ∑ k ∈ range (D.data ω r).size, (cylinder a).indicator (fun _ => (1:ℝ≥0∞)) (D.track k ω)
      = (counts D.data r a ω:ℝ≥0∞) := by
  rw [sum_range,counts,Snapshot.count,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  have he : D.track k.val ω ∈ cylinder a ↔ (D.data ω r).tags k = a := by
    change cut r (D.track k.val ω) = a ↔ _
    rw [D.cut_at]
  by_cases h : (D.data ω r).tags k = a
  · rw [Set.indicator_of_mem (he.mpr h),ite_eq_left h,Nat.cast_one]
  rw [Set.indicator_of_notMem (mt he.mp h),ite_eq_right h,Nat.cast_zero]

lemma Paths.cylinder_mass (D : Paths Ω) (P : Measure Ω) {a : Mark r} (ha : a ≠ 0) :
    D.intensity P (cylinder a) = ∫⁻ ω, (counts D.data r a ω:ℝ≥0∞) ∂P := by
  have ht := D.integrate_visible P r (measurable_const (a := (1:ℝ≥0∞)) |>.indicator
    (cylinder_meas a))
  rw [lintegral_indicator (cylinder_meas a),Measure.restrict_restrict (cylinder_meas a),
    Set.inter_eq_self_of_subset_left (cylinder_visible ha),lintegral_const,
    Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,one_mul] at ht
  exact ht.trans (lintegral_congr (D.cylinder_sum a))

end Subthree.Frob.Prefix
