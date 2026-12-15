import Subthree.LoebRayContinuity

/-! Lower ray inequalities persist under joint approximation in probability, with no continuity assumption on either marginal. -/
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

def ApproxLower (ν : Measure Ω) (X Y : Ω → ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ (X' Y' : Ω → ℝ) (D : Set Ω),
    Lower ν X' Y' ∧ ν.real D ≤ δ ∧ ∀ ω ∉ D, |X ω - X' ω| ≤ δ ∧ |Y ω - Y' ω| ≤ δ

theorem ApproxLower.lower [IsProbabilityMeasure ν] (h : ApproxLower ν X Y)
    (hx : Measurable X) (hy : Measurable Y) : Lower ν X Y := by
  apply lower_real.mpr
  intro a b
  have ht := (cdf_right (ν := ν) hx hy a b).add (step_lim.const_mul 3)
  rw [mul_zero,add_zero] at ht
  apply ge_of_tendsto' ht
  intro n
  obtain ⟨X',Y',D,hl,hd,he⟩ := h _ (step_positive n)
  refine (approx_events (C := enlarged X Y a b n) (D := D) ?_ ?_ ?_
    (lower_real.mp hl (a+step n) (b+step n))).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hd (by norm_num)) _)
  · intro ω hω
    refine or_iff_not_imp_right.mpr fun hw => ?_
    change X ω ≤ a at hω
    change X' ω ≤ _
    linarith [(abs_le.mp (he ω hw).1).1]
  · intro ω hω
    refine or_iff_not_imp_right.mpr fun hw => ?_
    change Y ω ≤ b at hω
    change Y' ω ≤ _
    linarith [(abs_le.mp (he ω hw).2).1]
  · rintro ω ⟨ha,hb⟩
    refine or_iff_not_imp_right.mpr fun hw => ?_
    change X' ω ≤ a + step n at ha
    change Y' ω ≤ b + step n at hb
    exact ⟨by linarith [(abs_le.mp (he ω hw).1).2],by linarith [(abs_le.mp (he ω hw).2).2]⟩

theorem ApproxLower.associated [IsProbabilityMeasure ν] (h : ApproxLower ν X Y)
    (hx : Measurable X) (hy : Measurable Y) :
    Compare.Associated (ν.map fun ω => (X ω,Y ω)) :=
  (h.lower hx hy).associated hx hy

end Subthree.Frob.Loeb
