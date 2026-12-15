import Subthree.PathRestrictedSigned

/-! The uncoloured insertion law transfers integrability of the raw score to the reduced score on the selected event. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S : Set Space} {B : Set (Fin k → Space)}
  {f : Ω × (Fin k → Space) → ℝ}
open Ramsey
variable {a : Ramsey.Model Ω Space} {j : Bool} {t : ℝ}

lemma reduced_integrable {M : Type} [MeasurableSpace M] {κ : Measure (Ω × M)}
    [IsFiniteMeasure κ] {T : Ramsey.Trial Ω M} {B : Set M} (h : Ramsey.Insert T P κ B) :
    IntegrableOn T.reduced (Prod.snd ⁻¹' B) κ := by
  obtain ⟨he,hi,_⟩ := h
  have hm : Integrable (fun x : ℝ => x) (P.map T.raw) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      T.rawMeas.aemeasurable).mpr hi
  change Integrable (id ∘ T.reduced) _
  rw [← integrable_map_measure measurable_id.aestronglyMeasurable T.reducedMeas.aemeasurable,he]
  exact hm.smul_measure (measure_ne_top _ _)

theorem Paths.Law.reduced_zero [IsProbabilityMeasure P] (hp : D.Law P)
    (hs : MeasurableSet S) (hb : MeasurableSet B) (hc : Centered P a j t)
    (hr : D.Removes P a r S j t k) :
    (∫ ω, D.realSum r S B (a.ordered j t k).reduced ω ∂P) = 0 := by
  obtain ⟨d,_⟩ := hp.split hr
  have hi := d.insert hb hc.1 hc.2
  have := hp.joint_finite r k hs
  rw [D.realSum_integral r hs hb (a.ordered j t k).reducedMeas (reduced_integrable hi)]
  exact hi.centred

end Subthree.Frob.Prefix
