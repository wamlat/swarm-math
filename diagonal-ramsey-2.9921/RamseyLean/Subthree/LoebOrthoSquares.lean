import Subthree.LoebAtomMoments

/-! A diagonal Gaussian family gives a collection of pairwise orthogonal centred square variables. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {X Y : Ω → ℝ} {J : Type} {H : J → Ω → ℝ}
variable [IsProbabilityMeasure ν] {d : J → ℝ} {t : ℝ}

structure DiagonalFamily (ν : Measure Ω) (H : J → Ω → ℝ) (d : J → ℝ) : Prop
    extends Family ν H where
  variance : ∀ i, (∫ ω, H i ω ^ 2 ∂ν) = d i
  off : ∀ i j, i ≠ j → (∫ ω, H i ω * H j ω ∂ν) = 0

def fluctuation (H : J → Ω → ℝ) (d : J → ℝ) (i : J) (ω : Ω) := H i ω ^ 2 - d i

variable (h : DiagonalFamily ν H d)
include h

omit [IsProbabilityMeasure ν] in
lemma DiagonalFamily.nonneg (i : J) : 0 ≤ d i := by
  rw [← h.variance i]
  exact integral_nonneg fun _ => sq_nonneg _

omit [IsProbabilityMeasure ν] in
lemma DiagonalFamily.fluctuation_lp (i : J) : MemLp (fluctuation H d i) 2 ν := by
  have hm : Measurable (fluctuation H d i) := ((h.meas i).pow_const _).sub measurable_const
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  by_cases he : d i = 0
  · have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (h.lp i).integrable_sq).mp
      ((h.variance i).trans he)
    apply (integrable_zero _ _ _).congr
    filter_upwards [hz] with ω hw
    simp [fluctuation,show H i ω ^ 2 = 0 from hw,he]
  apply Integrable.of_integral_ne_zero
  unfold fluctuation
  rw [(h.coordinate i).atom_second (h.meas i) (h.variance i)]
  exact div_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) he)) (by norm_num)

lemma DiagonalFamily.fluctuation_zero (i : J) : (∫ ω, fluctuation H d i ω ∂ν) = 0 := by
  unfold fluctuation
  rw [integral_sub (h.lp i).integrable_sq (integrable_const _),h.variance]
  simp

end Subthree.Frob.Loeb
