import Subthree.MeckeWindowSum

/-! The attached law on configurations cannot turn a null set of original outcomes into a positive event. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}
variable {f g : Space → ℝ} {y : Fin k → Space}

theorem Paths.joint_fst (D : Paths Ω) (P : Measure Ω) (r k : ℕ) (hs : MeasurableSet S) :
    QuasiMeasurePreserving Prod.fst (D.joint r S k P) P := by
  refine ⟨measurable_fst,Measure.AbsolutelyContinuous.mk ?_⟩
  intro T ht hz
  rw [Measure.map_apply measurable_fst ht,joint,
    Measure.bind_apply (ht.preimage measurable_fst) (D.atoms_meas r hs k).aemeasurable]
  refine Eq.trans (lintegral_congr_ae ?_) lintegral_zero
  filter_upwards [ae_iff.mpr (show P {x | ¬x ∉ T} = 0 by simpa using hz)] with ω hω
  rw [atoms,Measure.finsetSum_apply]
  apply sum_eq_zero
  intro t _
  rw [Measure.dirac_apply' _ (ht.preimage measurable_fst)]
  simp [Set.indicator,hω]

end Subthree.Frob.Prefix
