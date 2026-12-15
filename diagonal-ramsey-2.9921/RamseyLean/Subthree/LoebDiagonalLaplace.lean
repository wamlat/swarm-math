import Subthree.LoebOrthoProduct

/-! Product of the scalar identities for a family with diagonal covariance. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}
open _root_.Matrix
variable {M N : Matrix J J ℝ} {p : J → Bool} {u v : ℝ}
variable [DecidableEq J]

theorem diagonal_transform [IsProbabilityMeasure ν] (h : Family ν H) {d : J → ℝ}
    (hd : gram ν H = Matrix.diagonal d) :
    laplaceSq ν H 1 ^ 2 * (∏ j, (1 + 2 * d j)) = 1 := by
  have ho (i j : J) (hij : i ≠ j) : (∫ ω, H i ω * H j ω ∂ν) = 0 := by
    change gram ν H i j = 0
    rw [hd,Matrix.diagonal_apply_ne _ hij]
  have he : laplaceSq ν H 1 = ∏ j, ∫ ω, exp (-(H j ω ^ 2)) ∂ν := by
    simp only [laplaceSq,decay,squared,Pi.one_apply,one_mul,← sum_neg_distrib,exp_sum]
    exact h.product ho (f := fun _ x => exp (-(x^2))) (fun _ => by fun_prop) univ
  rw [he,← prod_pow,← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  have ht : d i = ∫ ω, H i ω * H i ω ∂ν := by
    change d i = gram ν H i i
    rw [hd,Matrix.diagonal_apply_eq]
  rw [ht]
  exact (h.coordinate i).square_transform (h.meas i)

end Subthree.Frob.Loeb
