import Subthree.LoebApproxRays

/-! Right continuity of the bivariate distribution along the chosen decreasing sequence. -/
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

lemma step_antitone : Antitone step := by
  intro m n h
  unfold step
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

lemma step_positive (n : ℕ) : 0 < step n := by unfold step; positivity

def enlarged (X Y : Ω → ℝ) (a b : ℝ) (n : ℕ) :=
  {ω | X ω ≤ a + 2 * step n ∧ Y ω ≤ b + 2 * step n}

theorem cdf_right [IsFiniteMeasure ν] (hx : Measurable X) (hy : Measurable Y) (a b : ℝ) :
    Tendsto (fun n => ν.real (enlarged X Y a b n)) atTop
      (𝓝 (ν.real {ω | X ω ≤ a ∧ Y ω ≤ b})) := by
  have hs (n : ℕ) : MeasurableSet (enlarged X Y a b n) :=
    (measurableSet_le hx measurable_const).inter (measurableSet_le hy measurable_const)
  have hm : Antitone (enlarged X Y a b) := by
    intro m n h ω hw
    have ht := mul_le_mul_of_nonneg_left (step_antitone h) (by norm_num : (0:ℝ) ≤ 2)
    exact ⟨hw.1.trans (add_le_add_right ht a),hw.2.trans (add_le_add_right ht b)⟩
  have he : (⋂ n, enlarged X Y a b n) = {ω | X ω ≤ a ∧ Y ω ≤ b} := by
    have hl (t : ℝ) : Tendsto (fun n => t + 2 * step n) atTop (𝓝 t) := by
      simpa using (step_lim.const_mul 2).const_add t
    ext ω
    rw [Set.mem_iInter]
    constructor
    · intro h
      exact ⟨ge_of_tendsto' (hl a) fun n => (h n).1,ge_of_tendsto' (hl b) fun n => (h n).2⟩
    · rintro ⟨ha,hb⟩ n
      have hp := step_positive n
      exact ⟨by linarith,by linarith⟩
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hs n).nullMeasurableSet)
    hm ⟨0,measure_ne_top _ _⟩
  rw [he] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp ht

end Subthree.Frob.Loeb
