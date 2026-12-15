import Subthree.RunIndependentSample

/-! On every measurable event of the selected marks, the reduced score remains centred under the removal identity. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
open Ramsey Compare
variable {M : Type} [MeasurableSpace M] {τ : Trial Ω M} {κ : Measure (Ω × M)}
  {Λ : Measure M} {a : Ramsey.Model Ω Space} {j : Bool} {t : ℝ}

theorem Removal.center [IsFiniteMeasure Λ] (h : Removal τ P κ Λ)
    (hi : Integrable τ.raw P) (hc : (∫ ω, τ.raw ω ∂P) = 0)
    {B : Set M} (hb : MeasurableSet B) :
    IntegrableOn τ.reduced (Prod.snd ⁻¹' B) κ ∧ (∫ z in Prod.snd ⁻¹' B, τ.reduced z ∂κ) = 0 := by
  have hg (ν : Measure ℝ) : AEStronglyMeasurable (id : ℝ → ℝ) ν :=
    measurable_id.aestronglyMeasurable
  have hh : Integrable id (P.map τ.raw) :=
    (integrable_map_measure (hg _) τ.rawMeas.aemeasurable).mpr hi
  constructor
  · apply (integrable_map_measure (hg _) τ.reducedMeas.aemeasurable).mp
    rw [h B hb]
    exact hh.smul_measure (measure_ne_top Λ B)
  have he := congrArg (fun ν : Measure ℝ => ∫ y, id y ∂ν) (h B hb)
  rw [integral_map τ.reducedMeas.aemeasurable (hg _),integral_smul_measure,
    integral_map τ.rawMeas.aemeasurable (hg _)] at he
  simpa only [id_eq,hc,smul_zero] using he

end Subthree.Frob.Prefix
