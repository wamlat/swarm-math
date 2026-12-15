import Subthree.LoebWeakLimit

/-! Independence is preserved by joint almost sure limits and by limits in probability. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {G H : Type} [MetricSpace G] [MeasurableSpace G] [BorelSpace G]
  [MetricSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {X : Ω → G} {Y : Ω → H} {x : ℕ → Ω → G} {y : ℕ → Ω → H}

theorem indep_ae_limit [IsProbabilityMeasure ν] (m : Measurable X) (n : Measurable Y)
    (mx : ∀ i, Measurable (x i)) (my : ∀ i, Measurable (y i))
    (hx : ∀ᵐ ω ∂ν, Tendsto (fun i => x i ω) atTop (𝓝 (X ω)))
    (hy : ∀ᵐ ω ∂ν, Tendsto (fun i => y i ω) atTop (𝓝 (Y ω)))
    (h : ∀ i, IndepFun (x i) (y i) ν) : IndepFun X Y ν := by
  apply (indepFun_iff_map_prod_eq_prod_map_map m.aemeasurable n.aemeasurable).mpr
  rw [Measure.map_prod_map _ _ m n]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hl := test_ae_limit (m.prodMk n) (fun i => (mx i).prodMk (my i))
    ((hx.and hy).mono fun _ hw => hw.1.prodMk_nhds hw.2) f
  have hr := test_ae_limit (ν := ν.prod ν) (m.prodMap n)
    (fun i => (mx i).prodMap (my i))
    (((Measure.quasiMeasurePreserving_fst.ae hx).and
      (Measure.quasiMeasurePreserving_snd.ae hy)).mono fun _ hw =>
        hw.1.prodMk_nhds hw.2) f
  refine tendsto_nhds_unique hl (hr.congr' (Eventually.of_forall fun i => ?_))
  dsimp only
  rw [(h i).map_prod_eq_prod_map_map (mx i).aemeasurable (my i).aemeasurable,
    Measure.map_prod_map _ _ (mx i) (my i)]

theorem indep_limit [IsProbabilityMeasure ν] (m : Measurable X) (n : Measurable Y)
    (mx : ∀ i, Measurable (x i)) (my : ∀ i, Measurable (y i))
    (hx : TendstoInMeasure ν x atTop X) (hy : TendstoInMeasure ν y atTop Y)
    (h : ∀ i, IndepFun (x i) (y i) ν) : IndepFun X Y ν := by
  obtain ⟨a,ha,h₁⟩ := hx.exists_seq_tendsto_ae
  obtain ⟨b,hb,h₂⟩ := (hy.comp ha.tendsto_atTop).exists_seq_tendsto_ae
  exact indep_ae_limit m n (fun i => mx (a (b i))) (fun i => my (a (b i)))
    (h₁.mono fun _ ht => ht.comp hb.tendsto_atTop) h₂ (fun i => h _)

end Subthree.Frob.Loeb
