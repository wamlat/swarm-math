import Subthree.PathCoordinates

/-! The first and second mark moments are controlled by the original count and its square. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {f g : Space → ℝ}

lemma Paths.from_total (D : Paths Ω) (P : Measure Ω) (r : ℕ) (hf : Measurable f)
    (hn : ∀ y, 0 ≤ f y) (hz : ∀ y ∉ visible r, f y = 0)
    (hi : Integrable (D.total r Set.univ f) P) :
    Integrable f (D.intensity P) ∧
      ∫ y, f y ∂D.intensity P = ∫ ω, D.total r Set.univ f ω ∂P := by
  have hj := (D.integrable_pos P r MeasurableSet.univ hf hn).mp hi
  have he := D.integral_pos P r MeasurableSet.univ hf hn hj
  rw [Set.inter_univ] at hj he
  exact ⟨hj.integrable_of_forall_notMem_eq_zero hz,
    (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm.trans he.symm⟩

theorem Paths.read_mean (D : Paths Ω) (P : Measure Ω) (r : ℕ)
    (hi : Integrable (fun ω => readout (D.data ω) r) P) :
    Integrable (coord r) (D.intensity P) ∧
      ∫ y, coord r y ∂D.intensity P = ∫ ω, readout (D.data ω) r ∂P := by
  simp_rw [← D.coord_read] at hi ⊢
  exact D.from_total P r (coord_meas r) (coord_nn r) (fun _ => coord_zero r) hi

theorem Paths.read_square (D : Paths Ω) (P : Measure Ω) (r : ℕ)
    (hi : Integrable (fun ω => readout (D.data ω) r ^ 2) P) :
    Integrable (fun y => coord r y ^ 2) (D.intensity P) ∧
      ∫ y, coord r y ^ 2 ∂D.intensity P ≤ ∫ ω, readout (D.data ω) r ^ 2 ∂P := by
  let f := fun y => coord r y ^ 2
  have hf : Measurable f := (coord_meas r).pow_const _
  have ht (ω) : D.total r Set.univ f ω ≤ readout (D.data ω) r ^ 2 := by
    rw [← D.coord_read]
    exact sum_sq_le_sq_sum_of_nonneg (fun _ _ => coord_nn r _)
  have hn (y) : 0 ≤ f y := sq_nonneg _
  have hj : Integrable (D.total r Set.univ f) P := by
    apply hi.mono' (D.total_meas r MeasurableSet.univ hf).aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (D.total_nonneg r Set.univ hn ω)]
      exact ht ω
  obtain ⟨he,hm⟩ := D.from_total P r hf hn (fun y hy => by simp [f,coord_zero r hy]) hj
  exact ⟨he,hm.trans_le (integral_mono hj hi ht)⟩

end Subthree.Frob.Prefix
