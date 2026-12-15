import Subthree.LoebSpectrumPole

/-! The spectrum class is closed along centred limits in probability with convergent second moments. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable [IsProbabilityMeasure ν] {F : ℕ → Ω → ℝ} {q : ℝ}

theorem ordered_limit (hx : Measurable X) (hi : MemLp X 2 ν)
    (hz : (∫ ω, X ω ∂ν) = 0) (L : ∀ n, OrderedLaw ν (F n))
    (hl : TendstoInMeasure ν F atTop X)
    (hd : Tendsto (fun n => second ν (F n)) atTop (𝓝 (second ν X))) :
    Nonempty (Marginal.Spectrum (ν.map X)) := by
  have hp : IsProbabilityMeasure (ν.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have he : Marginal.V (ν.map X) = second ν X :=
    integral_map hx.aemeasurable (by fun_prop)
  obtain ⟨b,hb,ha⟩ := hl.exists_seq_tendsto_ae
  have ht : Tendsto (fun n => second ν (F (b n))) U (𝓝 (Marginal.V (ν.map X))) := by
    rw [he]
    exact (hd.comp hb.tendsto_atTop).mono_left fun _ hu => Ultra.large hu
  obtain ⟨c,hc,hm⟩ := limit_transform (F := fun n => F (b n)) (fun n => L (b n)) hx ha ht
  refine ⟨spectrum hm hc ?_ ?_ ?_⟩
  · rw [integrable_map_measure (by fun_prop) hx.aemeasurable]
    exact hi.integrable (by norm_num)
  · rw [integral_map hx.aemeasurable (by fun_prop),hz]
  rw [integrable_map_measure (by fun_prop) hx.aemeasurable]
  exact hi.integrable_sq

theorem finite_limit {I : ℕ → Type} [∀ n, Fintype (I n)]
    (hx : Measurable X) (hi : MemLp X 2 ν) (hz : (∫ ω, X ω ∂ν) = 0)
    (h : ∀ n, Nonempty (FiniteAtoms ν (F n) (I n)))
    (hl : TendstoInMeasure ν F atTop X)
    (hd : Tendsto (fun n => second ν (F n)) atTop (𝓝 (second ν X))) :
    Nonempty (Marginal.Spectrum (ν.map X)) :=
  ordered_limit hx hi hz (fun n => Classical.choice (Classical.choice (h n)).ordered) hl hd

end Subthree.Frob.Loeb
