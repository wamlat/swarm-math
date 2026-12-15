import Subthree.LoebPrincipalMinors

/-! Orthogonal change of coordinates and the determinant of a shifted, scaled positive semidefinite matrix. -/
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

lemma det_turn {Q : Matrix J J ℝ} (hq : Orth Q) (M : Matrix J J ℝ) :
    (Qᵀ * M * Q).det = M.det := by
  rw [det_mul,det_mul,mul_right_comm,← det_mul,hq.left,det_one,one_mul]

theorem det_shift {Q : Matrix J J ℝ} {d : J → ℝ} (hq : Orth Q)
    (hd : Qᵀ * M * Q = Matrix.diagonal d) (a b : ℝ) :
    (a • (1 : Matrix J J ℝ) + b • M).det = ∏ i, (a + b * d i) := by
  rw [← det_turn hq,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_one,hq.left,hd]
  have he : a • (1 : Matrix J J ℝ) + b • Matrix.diagonal d =
      Matrix.diagonal (fun i => a + b*d i) := by
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [h]
  rw [he,det_diagonal]

end Subthree.Frob.Loeb
