import Subthree.PathRestrictedSum

/-! The nonnegative integral of the selected sum is the restricted integral under the counting measure. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S : Set Space} {B : Set (Fin k → Space)}
  {f : Ω × (Fin k → Space) → ℝ}

lemma Paths.realSum_lintegral (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S)
    (hb : MeasurableSet B) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (P : Measure Ω) :
    (∫⁻ ω, ENNReal.ofReal (D.realSum r S B f ω) ∂P) =
      ∫⁻ p in Prod.snd ⁻¹' B, ENNReal.ofReal (f p) ∂D.joint r S k P := by
  rw [← lintegral_indicator (measurable_snd hb),
    D.joint_integral r hs P (hf.ennreal_ofReal.indicator (measurable_snd hb))]
  apply lintegral_congr
  intro ω
  rw [realSum,ENNReal.ofReal_sum_of_nonneg (fun _ _ => hn _),D.marked_filter,sum_filter,addUp]
  apply sum_congr rfl
  intro a _
  simp [Set.indicator]

end Subthree.Frob.Prefix
