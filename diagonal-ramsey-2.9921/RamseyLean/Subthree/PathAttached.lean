import Subthree.PathAtoms

/-! The joint measure satisfies the attached list identity for arbitrary measurable mark selections. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}

theorem Paths.joint_integral (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S) (P : Measure Ω)
    {f : Ω × (Fin k → Space) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂D.joint r S k P = ∫⁻ ω, D.addUp r S k f ω ∂P := by
  rw [joint,Measure.lintegral_bind (D.atoms_meas r hs k).aemeasurable hf.aemeasurable]
  apply lintegral_congr
  intro ω
  rw [atoms,lintegral_finsetSum_measure]
  exact sum_congr rfl fun _ _ => lintegral_dirac' _ hf

theorem Paths.attached (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S) (k : ℕ)
    (P : Measure Ω) :
    Ramsey.Attached P (D.tuples r S k) (D.joint r S k P) :=
  fun f hf => (D.joint_integral r hs P hf).trans (lintegral_congr (D.addUp_list r S k f))

theorem Paths.joint_tally (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S) (P : Measure Ω)
    {f : (Fin k → Space) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z.2 ∂D.joint r S k P = ∫⁻ ω, Ramsey.Tally (D.tuples r S k) f ω ∂P :=
  D.attached r hs k P (fun z => f z.2) (hf.comp measurable_snd)

end Subthree.Frob.Prefix
