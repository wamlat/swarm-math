import Subthree.LoebOrthoSquares

/-! Mixed second moments of the centred squares and a variance identity for orthogonal sums. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {X Y : Ω → ℝ} {J : Type} {H : J → Ω → ℝ}
variable [IsProbabilityMeasure ν] {d : J → ℝ} {t : ℝ}

theorem DiagonalFamily.orthogonal (h : DiagonalFamily ν H d) {i j : J} (hij : i ≠ j) :
    (∫ ω, fluctuation H d i ω * fluctuation H d j ω ∂ν) = 0 := by
  have hi := (normal_pair h.normal i j).independent (h.meas i) (h.meas j) (h.lp i)
    (h.lp j) (h.off i j hij)
  have he := hi.integral_fun_comp_mul_comp (f := fun x => x^2 - d i)
    (g := fun y => y^2 - d j) (h.meas i).aemeasurable (h.meas j).aemeasurable
    (by fun_prop) (by fun_prop)
  exact he.trans (by
    change (∫ ω, fluctuation H d i ω ∂ν) * (∫ ω, fluctuation H d j ω ∂ν) = 0
    rw [h.fluctuation_zero,zero_mul])

omit [IsProbabilityMeasure ν] in
theorem variance_add (hx : MemLp X 2 ν) (hy : MemLp Y 2 ν)
    (h : (∫ ω, X ω * Y ω ∂ν) = 0) :
    (∫ ω, (X ω + Y ω) ^ 2 ∂ν) = (∫ ω, X ω ^ 2 ∂ν) + ∫ ω, Y ω ^ 2 ∂ν := by
  simpa only [one_mul] using orthogonal_sum hx hy h 1 1

omit [IsProbabilityMeasure ν] in
theorem orthogonal_variance (hl : ∀ i, MemLp (H i) 2 ν)
    (ho : ∀ i j, i ≠ j → (∫ ω, H i ω * H j ω ∂ν) = 0) (s : Finset J) :
    (∫ ω, (∑ i ∈ s, H i ω) ^ 2 ∂ν) = ∑ i ∈ s, ∫ ω, H i ω ^ 2 ∂ν := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    rw [variance_add (hl i) (memLp_finsetSum s (f := H) fun j _ => hl j),ih]
    simp_rw [mul_sum]
    rw [integral_finsetSum _ (f := fun j ω => H i ω * H j ω) fun j _ => (hl i).integrable_mul (hl j)]
    exact sum_eq_zero fun j hj => ho i j (by rintro rfl; contradiction)

end Subthree.Frob.Loeb
