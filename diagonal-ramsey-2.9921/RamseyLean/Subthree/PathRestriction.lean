import Subthree.PathFilter

/-! Restricting the joint measure preserves the outcome and restricts every point of the tuple. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}

theorem Paths.joint_restrict (D : Paths Ω) (r k : ℕ) (hs : MeasurableSet S) (P : Measure Ω) :
    D.joint r S k P =
      (D.joint r Set.univ k P).restrict (Prod.snd ⁻¹' every k S) := by
  have hm : MeasurableSet ((Prod.snd : Ω × (Fin k → Space) → _) ⁻¹' every k S) :=
    (every_meas k hs).preimage measurable_snd
  have he (f : Ω × (Fin k → Space) → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ z, f z ∂D.joint r S k P =
        ∫⁻ z in Prod.snd ⁻¹' every k S, f z ∂D.joint r Set.univ k P := by
    rw [D.joint_integral r hs P hf,← lintegral_indicator hm,
      D.joint_integral r MeasurableSet.univ P (hf.indicator hm)]
    exact lintegral_congr (D.addUp_filter r k S f)
  apply Measure.ext
  intro A hA
  rw [← lintegral_indicator_one hA,← lintegral_indicator_one hA]
  exact he _ (measurable_const.indicator hA)

theorem Paths.Law.marginal (hp : D.Law P) (r k : ℕ) (hs : MeasurableSet S) :
    (D.joint r S k P).map Prod.snd =
      Measure.pi (fun _ : Fin k => (D.intensity P).restrict (visible r ∩ S)) := by
  have : IsFiniteMeasure ((D.intensity P).restrict (visible r)) :=
    isFiniteMeasure_restrict.mpr (hp.finite r).ne
  rw [D.joint_restrict r k hs,← Measure.restrict_map measurable_snd (every_meas k hs),
    hp.joint_marginal,every,Measure.restrict_pi_pi]
  simp only [Measure.restrict_restrict hs,Set.inter_comm S]

end Subthree.Frob.Prefix
