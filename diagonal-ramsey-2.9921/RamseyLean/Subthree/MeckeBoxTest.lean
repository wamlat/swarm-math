import Subthree.MeckeVisible

/-! On each box, integrating a report on the selected law amounts to adding the chosen tuple to an independent draw. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}

variable [IsFiniteMeasure P]

theorem Paths.Law.report_box (hp : D.Law P) (hg : Measurable G)
    (hi : D.Independent P G) (h : r ≤ s) (a : Fin k → Mark s)
    {f : Report Ξ k s → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in Prod.snd ⁻¹' box a, f (View.read s (D.original G z)) ∂D.joint r Set.univ k P =
    ∫⁻ z in Prod.snd ⁻¹' box a, f (View.read s (D.inserted G z)) ∂P.prod (D.draw r k P) := by
  let H : Ξ × (Mark s → ℕ) → ℝ≥0∞ := fun x => f (x.1,masses x.2,a)
  have hm : Measurable H := hf.comp (measurable_fst.prodMk
    (((masses_meas s).comp measurable_snd).prodMk measurable_const))
  have he : Measurable (fun ω => H (G ω,D.array s ω + orderVector a)) :=
    hm.comp (hg.prodMk ((hp.array_meas s).add measurable_const))
  have := hp.draw_finite r k
  refine Eq.trans ?_ ((hp.prefix_insert hg hi h a hm).trans
    ((product_box (D.draw r k P) a he).symm.trans ?_))
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem ((box_meas a).preimage measurable_snd)] with z hz
    rw [D.original_read,show heads s z.2 = a from hz]
  apply lintegral_congr_ae
  filter_upwards [hp.read_ae G h a] with z hz
  rw [hz]

end Subthree.Frob.Prefix
