import Subthree.LoebIndependentLimit

/-! A measurable function of a Gaussian block is independent of limits of functions of orthogonal finite blocks. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
  [Fintype A] [Fintype B] {s : A → J} {t : B → J}

variable {D : ℕ → Type} [∀ n, Fintype (D n)] {r : ∀ n, D n → J}
  {U V : Type} [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
  [MetricSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {f : (A → ℝ) → U} {g : ∀ n, (D n → ℝ) → V} {Q : Ω → V}

theorem Family.indep_limit [IsProbabilityMeasure ν] (h : Family ν H)
    (hz : ∀ n i k, (∫ ω, H (s i) ω * H (r n k) ω ∂ν) = 0)
    (hf : Measurable f) (hg : ∀ n, Measurable (g n)) (hq : Measurable Q)
    (ht : TendstoInMeasure ν (fun n => g n ∘ block H (r n)) atTop Q) :
    IndepFun (f ∘ block H s) Q ν := by
  have hm := hf.comp (block_meas h.meas s)
  have hc : TendstoInMeasure ν (fun _ : ℕ => f ∘ block H s) atTop (f ∘ block H s) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => hm.aestronglyMeasurable)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  exact Loeb.indep_limit hm hq (fun _ => hm)
    (fun n => (hg n).comp (block_meas h.meas (r n))) hc ht
    fun n => (h.indep_blocks (hz n)).comp hf (hg n)

end Subthree.Frob.Loeb
