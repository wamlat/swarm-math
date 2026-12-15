import Subthree.LoebBoxIntegral

/-! The same pointwise approximation works on the intersection, keeping the original dependence between the two blocks. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
variable {a b x y t : ℝ} {m n : ℕ}
variable [Fintype J] [Fintype K] {P : J → ExpSum} {R : K → ExpSum}

theorem cutoff_inter [IsFiniteMeasure ν] (hm : ∀ i, Measurable (H i))
    (hg : ∀ i, Measurable (G i)) (a : J → ℝ) (b : K → ℝ) :
    Tendsto (fun n => ∫ ω, boxTest (cuts a n) H ω * boxTest (cuts b n) G ω ∂ν)
      atTop (𝓝 (ν.real (slabs H a ∩ slabs G b))) := by
  apply limit_event ((slabs_meas hm a).inter (slabs_meas hg b))
    (fun n => (boxTest_meas (cuts a n) hm).mul (boxTest_meas (cuts b n) hg))
  · intro n ω
    have hl := boxTest_range (P := cuts a n) (fun i => cutoff_good (a i) n) H ω
    have hr := boxTest_range (P := cuts b n) (fun i => cutoff_good (b i) n) G ω
    exact ⟨mul_nonneg hl.1 hr.1,(mul_le_of_le_one_right hl.1 hr.2).trans hl.2⟩
  intro ω
  have he : (slabs H a ∩ slabs G b).indicator (1 : Ω → ℝ) ω =
      (slabs H a).indicator 1 ω * (slabs G b).indicator 1 ω := by
    by_cases h : ω ∈ slabs H a <;> simp [Set.indicator,h]
  rw [he]
  exact (cutoff_prod a H ω).mul (cutoff_prod b G ω)

end Subthree.Frob.Loeb
