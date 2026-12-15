import Subthree.PointJoint

/-! One coordinate has the Poisson probability mass function at its own expectation. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
variable {M : J → Ω → ℕ} {S : Finset J} {j : J}

theorem factorials.single (h : factorials μ M) (j : J) :
    WeightedMoments μ (M j) (fun _ => 1) (meanCount μ M j) 1 := by
  intro k
  let m (i : J) := if i = j then k else 0
  have he : falling M m = fun ω => ((M j ω).descFactorial k : ℝ) := by
    funext ω
    rw [falling,prod_eq_single j]
    · simp [m]
    · exact fun a _ ha => by simp [m,ha]
    simp
  have ht := h m
  rw [he,prod_eq_single j] at ht
  · simpa [m,meanCount] using ht
  · exact fun a _ ha => by simp [m,ha]
  simp

theorem factorials.point [IsFiniteMeasure μ] (h : factorials μ M) (hm : ∀ j, Measurable (M j))
    (j : J) (r : ℕ) :
    (μ.map (M j)) {r} = ENNReal.ofReal (pointWeight (meanCount μ M j) r) := by
  have he := ((h.single j).at_value (fun _ => zero_le_one) (hm j) r).2
  have hi (ω : Ω) : exactAt r (M j ω) =
      (M j ⁻¹' {r}).indicator (1 : Ω → ℝ) ω := by simp [Set.indicator,exactAt]
  simp only [one_mul,hi] at he
  rw [integral_indicator_one (hm j (measurableSet_singleton _))] at he
  rw [Measure.map_apply (hm j) (measurableSet_singleton _),← he,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Subthree.Poisson
