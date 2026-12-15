import Subthree.LoebRayAssociation

/-! Error bounds for lower ray probabilities when two variables agree within a tolerance off a small exceptional set. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory Compare
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {f g : ℝ → ℝ≥0∞} {X Y : Ω → ℝ} {d : ℝ}
open Set
variable {S T : Set ℝ}
variable {X' Y' : Ω → ℝ} {ε δ a b : ℝ}

theorem lower_real [IsFiniteMeasure ν] :
    Lower ν X Y ↔ ∀ a b : ℝ, ν.real {ω | X ω ≤ a} * ν.real {ω | Y ω ≤ b} ≤
      ν.real {ω | X ω ≤ a ∧ Y ω ≤ b} := by
  unfold Lower
  refine forall_congr' fun a => forall_congr' fun b => ?_
  simp only [measureReal_def,← ENNReal.toReal_mul,ENNReal.toReal_le_toReal
    (by finiteness : ν {ω | X ω ≤ a} * ν {ω | Y ω ≤ b} ≠ ⊤)
    (measure_ne_top ν _)]

lemma approx_events [IsProbabilityMeasure ν] {A B A' B' C D : Set Ω}
    (ha : A ⊆ A' ∪ D) (hb : B ⊆ B' ∪ D) (hc : A' ∩ B' ⊆ C ∪ D)
    (h : ν.real A' * ν.real B' ≤ ν.real (A' ∩ B')) :
    ν.real A * ν.real B ≤ ν.real C + 3 * ν.real D := by
  have h₁ := (measureReal_mono (μ := ν) ha).trans (measureReal_union_le _ _)
  have h₂ := (measureReal_mono (μ := ν) hb).trans (measureReal_union_le _ _)
  have h₃ := (measureReal_mono (μ := ν) hc).trans (measureReal_union_le _ _)
  have h₄ := mul_le_mul_of_nonneg_right h₁ (measureReal_nonneg (μ := ν) (s := B))
  have h₅ := mul_le_mul_of_nonneg_left h₂ (measureReal_nonneg (μ := ν) (s := A'))
  have hb' : ν.real D * ν.real B ≤ ν.real D :=
    mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
  have ha' : ν.real A' * ν.real D ≤ ν.real D :=
    mul_le_of_le_one_left measureReal_nonneg measureReal_le_one
  linarith

end Subthree.Frob.Loeb
