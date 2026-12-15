import Subthree.LoebDualTest

/-! Evaluate a real linear functional on a finite coordinate block by its scalar coefficients. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
  [Fintype A] [Fintype B] {s : A → J} {t : B → J}

def block (H : J → Ω → ℝ) (s : A → J) (ω : Ω) (i : A) := H (s i) ω

omit [Fintype A] in
lemma block_meas (h : ∀ j, Measurable (H j)) (s : A → J) : Measurable (block H s) :=
  Measurable.of_eval fun i => h (s i)

omit [MeasurableSpace Ω] in
theorem scalar_block (p : StrongDual ℝ (A → ℝ)) (s : A → J) (H : J → Ω → ℝ) :
    ∃ c : A → ℝ, p ∘ block H s = linear c s H := by
  let u (i : A) := p.comp (ContinuousLinearMap.single ℝ (fun _ : A => ℝ) i)
  refine ⟨fun i => u i 1,?_⟩
  funext ω
  rw [Function.comp_apply,← ContinuousLinearMap.sum_comp_single ℝ (fun _ : A => ℝ)]
  apply sum_congr rfl
  intro i _
  change u i (H (s i) ω) = u i 1 * H (s i) ω
  simpa only [smul_eq_mul,mul_one,mul_comm] using (u i).map_smul (H (s i) ω) 1

theorem indep_blocks [IsFiniteMeasure ν] (hh : ∀ j, Measurable (H j))
    (hg : ∀ j, Measurable (G j)) (s : A → J) (t : B → K)
    (hi : ∀ (c : A → ℝ) (d : B → ℝ), IndepFun (linear c s H) (linear d t G) ν) :
    IndepFun (block H s) (block G t) ν := by
  apply indep_linear (block_meas hh s) (block_meas hg t)
  intro p q
  obtain ⟨c,hc⟩ := scalar_block p s H
  obtain ⟨d,hd⟩ := scalar_block q t G
  rw [hc,hd]
  exact hi c d

end Subthree.Frob.Loeb
