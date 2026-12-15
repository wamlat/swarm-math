import Subthree.MeckePartition

/-! Almost every independent tuple belongs to the window where it was drawn, also at any finer depth. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}

lemma Paths.Law.visible_draw (hp : D.Law P) (h : r ≤ s) (k : ℕ) :
    ∀ᵐ y ∂D.draw r k P, y ∈ every k (visible s) := by
  have : IsFiniteMeasure ((D.intensity P).restrict (visible r)) :=
    isFiniteMeasure_restrict.mpr (hp.finite r).ne
  simp only [every,Set.mem_univ_pi]
  apply ae_all_iff.mpr
  intro j
  apply (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin k => (D.intensity P).restrict (visible r)) j).ae
  filter_upwards [ae_restrict_mem (visible_meas r)] with y hy
  exact visible_mono h hy

omit [MeasurableSpace Ξ] in
lemma Paths.Law.read_ae (hp : D.Law P) (G : Ω → Ξ) (h : r ≤ s) (a : Fin k → Mark s) :
    ∀ᵐ z ∂(P.prod (D.draw r k P)).restrict (Prod.snd ⁻¹' box a),
      View.read s (D.inserted G z) = (G z.1,masses (D.array s z.1 + orderVector a),a) := by
  filter_upwards [ae_restrict_mem ((box_meas a).preimage measurable_snd),
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae (hp.visible_draw h k))] with z hz hv
  rw [D.inserted_read G s z hv,show heads s z.2 = a from hz]

end Subthree.Frob.Prefix
