import Subthree.LoebNormalCopies

/-! Coordinatewise linear mixing of two independent copies preserves joint normality. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {X Y : Ω → ℝ} {J : Type} {H : J → Ω → ℝ}

def mix (H : J → Ω → ℝ) (a b : J → ℝ) (i : J) (ω : Ω × Ω) :=
  a i * H i ω.1 + b i * H i ω.2

omit [MeasurableSpace Ω] in
lemma linear_mix [Fintype A] (a b : J → ℝ) (c : A → ℝ) (s : A → J) :
    linear c s (mix H a b) = fun ω : Ω × Ω =>
      linear (fun i => c i * a (s i)) s H ω.1 + linear (fun i => c i * b (s i)) s H ω.2 := by
  funext ω
  simp only [linear,mix,mul_add,sum_add_distrib,mul_assoc]

theorem Family.mix [IsProbabilityMeasure ν] (h : Family ν H) (a b : J → ℝ) :
    Family (ν.prod ν) (Loeb.mix H a b) := by
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · exact (measurable_const.mul ((h.meas i).comp measurable_fst)).add
      (measurable_const.mul ((h.meas i).comp measurable_snd))
  · exact ((h.lp i).comp_fst ν |>.const_mul (a i)).add
      ((h.lp i).comp_snd ν |>.const_mul (b i))
  intro A _ c s
  rw [linear_mix]
  exact normal_copies (h.projection _ s) (h.projection _ s)
    (linear_meas h.meas _ _) (linear_meas h.meas _ _)
    (h.linear_lp _ _) (h.linear_lp _ _)

end Subthree.Frob.Loeb
