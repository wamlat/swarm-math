import Subthree.WindowSample

/-! Restricting to outcomes with exactly as many points as the tuple has positions gives a constant multiplicity. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {m : ℕ} {H : (Fin k → Space) → ℝ≥0∞}

def Paths.slice (D : Paths Ω) (r : ℕ) (S : Set Space) (m : ℕ) (E : Set Ω) :=
  E ∩ D.population r S ⁻¹' {m}

lemma Paths.slice_meas (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S) (m : ℕ)
    {E : Set Ω} (he : MeasurableSet E) : MeasurableSet (D.slice r S m E) :=
  he.inter (D.population_meas r hs (measurableSet_singleton _))

lemma Paths.enumerated_sum (D : Paths Ω) (r : ℕ) (S : Set Space)
    (H : (Fin k → Space) → ℝ≥0∞) (m : ℕ) (E : Set Ω) (B : Set ℝ≥0∞) (ω : Ω) :
    D.addUp r S m ((D.slice r S m E ×ˢ (allTally H ⁻¹' B)).indicator 1) ω =
      (D.slice r S m E ∩ D.statistic r S H ⁻¹' B).indicator (fun _ => arrangements m) ω := by
  by_cases h : ω ∈ D.slice r S m E
  · have he : D.addUp r S m ((D.slice r S m E ×ˢ (allTally H ⁻¹' B)).indicator 1) ω =
        ∑ _a ∈ choices (D.members r S ω) m, (if D.statistic r S H ω ∈ B then 1 else 0) := by
      apply sum_congr rfl
      intro a ha
      simp only [Set.indicator,Set.mem_prod,Set.mem_preimage,h,
        D.enumeration r S H ω (show D.population r S ω = m from h.2) ha,true_and,Pi.one_apply]
    rw [he,sum_const,nsmul_eq_mul,choice_card (show (D.members r S ω).card = m from h.2)]
    by_cases hv : D.statistic r S H ω ∈ B <;> simp [Set.indicator,h,hv]
  simp [addUp,Set.indicator,h]

end Subthree.Frob.Prefix
