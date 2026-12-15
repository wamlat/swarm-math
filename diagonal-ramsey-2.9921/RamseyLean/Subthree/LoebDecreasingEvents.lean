import Subthree.LoebSlabTest

/-! Pass a probability lower bound to decreasing intersections of two sequences of events. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}

theorem decreasing_pairs [IsFiniteMeasure ν] {P Q : ℕ → Set Ω}
    (hp : ∀ n, MeasurableSet (P n)) (hq : ∀ n, MeasurableSet (Q n))
    (hm : Antitone P) (hn : Antitone Q)
    (h : ∀ n, ν (P n) * ν (Q n) ≤ ν (P n ∩ Q n)) :
    ν (⋂ n, P n) * ν (⋂ n, Q n) ≤ ν ((⋂ n, P n) ∩ (⋂ n, Q n)) := by
  have hh : Antitone (fun n => P n ∩ Q n) :=
    fun _ _ hab => Set.inter_subset_inter (hm hab) (hn hab)
  have he : (⋂ n, P n ∩ Q n) = (⋂ n, P n) ∩ (⋂ n, Q n) := by
    ext ω
    simp only [Set.mem_iInter,Set.mem_inter_iff,forall_and]
  have hl := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => ((hp n).inter (hq n)).nullMeasurableSet) hh ⟨0,measure_ne_top _ _⟩
  rw [he] at hl
  apply ge_of_tendsto' hl
  intro n
  exact (mul_le_mul' (measure_mono (Set.iInter_subset P n))
    (measure_mono (Set.iInter_subset Q n))).trans (h n)

end Subthree.Frob.Loeb
