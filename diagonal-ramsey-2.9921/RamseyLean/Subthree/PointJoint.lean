import Subthree.PointInsert

/-! Compute joint point probabilities of the entire finite vector of counts. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
variable {M : J → Ω → ℕ} {S : Finset J} {j : J}

omit [MeasurableSpace Ω] in
lemma vector_test (M : J → Ω → ℕ) (v : J → ℕ) (ω : Ω) :
    (∏ j, exactAt (v j) (M j ω)) =
      ((fun x j => M j x) ⁻¹' {v}).indicator (1 : Ω → ℝ) ω := by
  by_cases h : (fun j => M j ω) = v
  · subst v
    rw [Set.indicator_of_mem (by exact rfl)]
    simp [exactAt]
  rw [Set.indicator_of_notMem (by exact h)]
  have ht : ∃ j, M j ω ≠ v j := not_forall.mp (mt funext h)
  obtain ⟨j,hj⟩ := ht
  exact prod_eq_zero (mem_univ j) (by simp [exactAt,hj])

omit [Fintype J] in
lemma meanCount_pos (μ : Measure Ω) (M : J → Ω → ℕ) (j : J) :
    0 ≤ meanCount μ M j := integral_nonneg fun _ => Nat.cast_nonneg _

lemma pointWeight_nn {b : ℝ} (hb : 0 ≤ b) (r : ℕ) : 0 ≤ pointWeight b r := by
  unfold pointWeight
  positivity

theorem factorials.vector [IsFiniteMeasure μ] (h : factorials μ M) (hm : ∀ j, Measurable (M j))
    (v : J → ℕ) :
    (μ.map (fun ω j => M j ω)) {v} =
      ∏ j, ENNReal.ofReal (pointWeight (meanCount μ M j) (v j)) := by
  have hy := Measurable.of_eval (f := fun ω j => M j ω) hm
  have he := (h.tests (g := fun j => exactAt (v j))
    (b := fun j => pointWeight (meanCount μ M j) (v j))
    (fun j n => by unfold exactAt; split <;> norm_num)
    (fun j _ _ hW hw => hW.at_value hw (hm j) (v j))).2
  simp_rw [vector_test] at he
  rw [integral_indicator_one (hy (measurableSet_singleton _))] at he
  rw [Measure.map_apply hy (measurableSet_singleton _),← ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => pointWeight_nn (meanCount_pos _ _ _) _),← he,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Subthree.Poisson
