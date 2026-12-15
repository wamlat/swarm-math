import Subthree.PointSecond

/-! The squared norm of a compensated sum equals the integral of the squared jump on the selected marks. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {f g : Space → ℝ}
variable {F G : Ω × (Fin k → Space) → ℝ}
open ProbabilityTheory
variable [IsProbabilityMeasure P]

def Paths.center (D : Paths Ω) (P : Measure Ω) (r : ℕ) (S : Set Space)
    (f : Space → ℝ) (ω : Ω) := D.total r S f ω - ∫ y in visible r ∩ S, f y ∂D.intensity P

theorem Paths.Law.isometry (hp : D.Law P) (r : ℕ) (hs : MeasurableSet S) (hf : Measurable f)
    (hi : IntegrableOn f (visible r ∩ S) (D.intensity P))
    (hk : IntegrableOn (fun y => f y ^ 2) (visible r ∩ S) (D.intensity P)) :
    MemLp (D.center P r S f) 2 P ∧
      ∫ ω, D.center P r S f ω ^ 2 ∂P = ∫ y in visible r ∩ S, f y ^ 2 ∂D.intensity P := by
  obtain ⟨_,he⟩ := D.first P r hs hf hi
  obtain ⟨hu,hv⟩ := hp.square_mean r hs hf hi hk
  have ht := (memLp_two_iff_integrable_sq (D.total_meas r hs hf).aestronglyMeasurable).mpr hu
  refine ⟨ht.sub (memLp_const _),?_⟩
  have heq := (variance_eq_integral ht.aemeasurable).symm.trans (variance_eq_sub ht)
  simp only [Pi.pow_apply,he,hv,add_sub_cancel_right] at heq
  exact heq

end Subthree.Frob.Prefix
