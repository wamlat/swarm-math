import Subthree.WindowFactor

/-! Summing the population slices proves independence without dividing by an empty-window probability. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {m : ℕ} {H : (Fin k → Space) → ℝ≥0∞}
open ProbabilityTheory
variable {F : Ω → Ξ} {A : Set Ξ} {B : Set ℝ≥0∞}

theorem Paths.CompleteSelection.sum_factor (hc : D.CompleteSelection P r S F)
    (hs : MeasurableSet S) (hf : Measurable F) (hH : Measurable H) (ha : MeasurableSet A)
    (hb : MeasurableSet B) :
    P (F ⁻¹' A ∩ D.statistic r S H ⁻¹' B) =
      P (D.slice r S 0 (F ⁻¹' A)) * ∑' m, D.likelihood P r S H B m := by
  let E (m : ℕ) := D.slice r S m (F ⁻¹' A) ∩ D.statistic r S H ⁻¹' B
  have hd : Pairwise (Function.onFun Disjoint E) :=
    fun _ _ hn => (D.slice_disjoint r S (F ⁻¹' A) hn).mono
      Set.inter_subset_left Set.inter_subset_left
  have he : ⋃ m, E m = F ⁻¹' A ∩ D.statistic r S H ⁻¹' B := by
    unfold E
    rw [← Set.iUnion_inter,D.slice_union]
  rw [← he,measure_iUnion hd (fun m => (D.slice_meas r hs m (hf ha)).inter
    (D.statistic_meas r hs hH hb)),← ENNReal.tsum_mul_left]
  exact tsum_congr (hc.factor hs hf hH ha hb)

theorem Paths.CompleteSelection.independent [IsProbabilityMeasure P]
    (hc : D.CompleteSelection P r S F) (hs : MeasurableSet S) (hf : Measurable F)
    (hH : Measurable H) : IndepFun F (D.statistic r S H) P := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B ha hb
  have he {U : Set Ξ} {V : Set ℝ≥0∞} (hu : MeasurableSet U) (hv : MeasurableSet V) :=
    hc.sum_factor hs hf hH hu hv
  have h0 := he MeasurableSet.univ MeasurableSet.univ
  have h1 := he ha MeasurableSet.univ
  have h2 := he MeasurableSet.univ hb
  simp only [Set.preimage_univ,Set.inter_univ,Set.univ_inter,measure_univ] at h0 h1 h2
  rw [he ha hb,h1,h2,← mul_assoc,mul_assoc (P (D.slice r S 0 (F ⁻¹' A))),
    mul_comm _ (P (D.slice r S 0 Set.univ)),← h0,mul_one]

end Subthree.Frob.Prefix
