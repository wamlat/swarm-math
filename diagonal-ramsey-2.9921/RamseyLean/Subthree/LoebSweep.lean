import Subthree.LoebInterpolationSlope

/-! Comparison between the endpoints for every finite test satisfying the insertion sign condition. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}
variable {X : ℝ → J → Ω → ℝ} {d : Finset J → ℝ → ℝ} {u : ℝ}

theorem Interpolates.increases [IsFiniteMeasure ν] (h : Interpolates ν X d)
    (hp : ∀ j, (P j).Good) :
    (∫ ω, boxTest P (X 0) ω ∂ν) ≤ ∫ ω, boxTest P (X 1) ω ∂ν := by
  have h₀ := Set.left_mem_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one)
  have h₁ := Set.right_mem_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one)
  rw [← h.test_eq h₀ P,← h.test_eq h₁ P]
  exact h.monotone hp h₀ h₁ zero_le_one

variable {K : Type} [Fintype K]

omit [MeasurableSpace Ω] in
lemma test_sum (P : J → ExpSum) (R : K → ExpSum) (H : J → Ω → ℝ)
    (G : K → Ω → ℝ) (ω : Ω) :
    boxTest (Sum.elim P R) (Sum.elim H G) ω = boxTest P H ω * boxTest R G ω := by
  rw [boxTest,Fintype.prod_sum_type]
  rfl

def sweep (H : J → Ω → ℝ) (G : K → Ω → ℝ) (u : ℝ) : J ⊕ K → Ω × Ω → ℝ :=
  Sum.elim (fun j ω => H j ω.1) (fun k ω => u * G k ω.1 + √(1-u^2) * G k ω.2)

omit [Fintype J] [Fintype K] in
lemma sweep_meas {G : K → Ω → ℝ} (hh : ∀ j, Measurable (H j)) (hg : ∀ k, Measurable (G k))
    (u : ℝ) (i : J ⊕ K) : Measurable (sweep H G u i) := by
  cases i with
  | inl j => exact (hh j).comp measurable_fst
  | inr k =>
    exact (measurable_const.mul ((hg k).comp measurable_fst)).add
      (measurable_const.mul ((hg k).comp measurable_snd))

end Subthree.Frob.Loeb
