import Subthree.LoebBlockMatrix

/-! Expansion of a determinant with independent row weights in principal minors, including the empty minor. -/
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

def principal (M : Matrix J J ℝ) (s : Finset J) : Matrix s s ℝ :=
  M.submatrix Subtype.val Subtype.val

lemma principal_weight (M : Matrix J J ℝ) (s : Finset J) (t : J → ℝ) :
    (principal (Matrix.diagonal t * M) s).det =
      (principal M s).det * rateProd s t := by
  have he : principal (Matrix.diagonal t * M) s =
      Matrix.of fun i j : s => t i.val * principal M s i j := by
    ext i j
    exact Matrix.diagonal_mul t M i j
  rw [he,det_mul_column,rateProd,mul_comm]
  exact congrArg ((principal M s).det * ·) (prod_finset_coe t s)

lemma det_principal (M : Matrix J J ℝ) :
    (1 + M).det = ∑ s : Finset J, (principal M s).det := by
  rw [add_comm]
  let D := (detRowAlternating : (J → ℝ) [⋀^J]→ₗ[ℝ] ℝ)
  change D (M.row + (1 : Matrix J J ℝ).row) = _
  rw [D.map_add_univ]
  exact sum_congr rfl fun s _ => det_piecewise_one_eq_submatrix_det M s

theorem det_rates (M : Matrix J J ℝ) (t : J → ℝ) :
    (1 + Matrix.diagonal t * M).det =
      ∑ s, (principal M s).det * rateProd s t := by
  rw [det_principal]
  exact sum_congr rfl fun s _ => principal_weight M s t

end Subthree.Frob.Loeb
