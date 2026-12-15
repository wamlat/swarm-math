import Subthree.LoebWickCross

/-! The matrix of half the tested quadratic form on a finite Gaussian block. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable [IsProbabilityMeasure ν] {F : ℕ → Ω → ℝ} {q : ℝ}
variable {Y : Ω → ℝ} {H : J → Ω → ℝ}
open _root_.Matrix
variable {M N : Matrix J J ℝ} {Q : Ω → ℝ}

omit [Fintype J] in
lemma Family.sq_lp (h : Family ν H) (j : J) : MemLp (fun ω => H j ω ^ 2) 2 ν :=
  (h.coordinate j).sq_lp (h.meas j) (h.lp j)

omit [Fintype J] in
lemma Family.cross_lp (h : Family ν H) (i j : J) : MemLp (fun ω => H i ω * H j ω) 2 ν := by
  refine ((h.sq_lp i).add (h.sq_lp j)).of_le
    ((h.meas i).mul (h.meas j)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (H i ω + H j ω)],
    by nlinarith [sq_nonneg (H i ω - H j ω)]⟩

def squareMatrix (ν : Measure Ω) (H : J → Ω → ℝ) (Q : Ω → ℝ) : Matrix J J ℝ :=
  Matrix.of fun i j => (∫ ω, Q ω * (H i ω * H j ω) ∂ν)/2

omit [Fintype J] [IsProbabilityMeasure ν] in
lemma squareMatrix_symm (ν : Measure Ω) (H : J → Ω → ℝ) (Q : Ω → ℝ) :
    (squareMatrix ν H Q).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [squareMatrix,of_apply,star_trivial]
  exact congrArg (· / 2) (integral_congr_ae
    (Eventually.of_forall fun ω => congrArg (Q ω * ·) (mul_comm _ _)))

end Subthree.Frob.Loeb
