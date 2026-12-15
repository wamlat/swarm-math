import Subthree.LoebExpInsertion

/-! Laplace transform of the vector of squares and its finite test expansion. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}

def squared (H : J → Ω → ℝ) (ω : Ω) (j : J) := H j ω ^ 2

def laplaceSq (ν : Measure Ω) (H : J → Ω → ℝ) (t : J → ℝ) :=
  ∫ ω, decay t (squared H ω) ∂ν

lemma decay_le_one (ht : 0 ≤ t) (hz : 0 ≤ z) : decay t z ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun i _ => mul_nonneg (ht i) (hz i)))

omit [Fintype J] [MeasurableSpace Ω] in
lemma squared_nonneg (H : J → Ω → ℝ) (ω : Ω) : 0 ≤ squared H ω := fun _ => sq_nonneg _

lemma decay_integrable [IsFiniteMeasure ν] (hh : ∀ j, Measurable (H j)) (ht : 0 ≤ t) :
    Integrable (fun ω => decay t (squared H ω)) ν := by
  apply (integrable_const (1:ℝ)).mono_nonneg _ (Eventually.of_forall fun _ => (exp_pos _).le)
    (Eventually.of_forall fun ω => decay_le_one ht (squared_nonneg H ω))
  apply Measurable.aestronglyMeasurable
  unfold squared
  fun_prop

theorem test_expansion [IsFiniteMeasure ν] (P : J → ExpSum) (hh : ∀ j, Measurable (H j)) :
    (∫ ω, boxTest P H ω ∂ν) = ∑ r, massAt P r * laplaceSq ν H (rates P r) := by
  have he (ω) : boxTest P H ω = ∑ r, massAt P r * decay (rates P r) (squared H ω) :=
    grid_expansion P (squared H ω)
  simp_rw [he]
  rw [integral_finsetSum _ (fun r _ =>
    (decay_integrable hh (rate_nonneg P r)).const_mul (massAt P r))]
  simp only [integral_const_mul,laplaceSq]

end Subthree.Frob.Loeb
