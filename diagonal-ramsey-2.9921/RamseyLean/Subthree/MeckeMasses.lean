import Subthree.MeckeViews

/-! Turn the array of counts into its discrete measure and recover it from singletons. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}

def masses (v : Mark s → ℕ) := Measure.sum fun b => (v b:ℝ≥0∞) • Measure.dirac b

lemma masses_meas (s : ℕ) : Measurable (masses (s := s)) := by
  apply Measure.measurable_of_measurable_coe
  intro T ht
  simp only [masses,Measure.sum_apply _ ht,Measure.smul_apply,smul_eq_mul]
  apply Measurable.tsum
  intro b
  exact ((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp (measurable_pi_apply b)).mul measurable_const

lemma masses_of_singletons (m : Measure (Mark s)) (v : Mark s → ℕ)
    (he : ∀ b, m {b} = (v b:ℝ≥0∞)) : m = masses v := by
  conv_lhs => rw [← Measure.sum_smul_dirac m]
  simp_rw [he]
  rfl

lemma Paths.cloud_array (D : Paths Ω) (s : ℕ) (ω : Ω) :
    (D.cloud s ω).map (cut s) = masses (D.array s ω) := by
  apply masses_of_singletons
  intro b
  rw [Measure.map_apply (cut_meas s) (measurableSet_singleton _)]
  change D.cloud s ω (cylinder b) = _
  rw [D.cloud_apply s ω (cylinder_meas _)]
  exact D.cylinder_sum b ω

omit [MeasurableSpace Ξ] in
lemma Paths.original_read (D : Paths Ω) (G : Ω → Ξ) (s : ℕ) (z : Ω × (Fin k → Space)) :
    View.read s (D.original G z) = (G z.1,masses (D.array s z.1),heads s z.2) := by
  simp only [View.read,original,cloud_array]

end Subthree.Frob.Prefix
