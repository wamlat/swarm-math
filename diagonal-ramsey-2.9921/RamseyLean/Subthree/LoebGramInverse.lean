import Subthree.RunRegularComparison

/-! Inverting only the nonzero eigenvalues gives an inner inverse for any symmetric Gram matrix. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open _root_.Matrix
variable {J : Type} [Fintype J] [DecidableEq J] {M N T : Matrix J J ℝ}

lemma undo_rotation (Q : Matrix J J ℝ) (hq : Orth Q) (M : Matrix J J ℝ) :
    Q * (Qᵀ * M * Q) * Qᵀ = M := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hq.right,Matrix.one_mul,
    Matrix.mul_assoc,hq.right,Matrix.mul_one]

theorem inner_inverse (hm : M.IsHermitian) :
    ∃ T : Matrix J J ℝ, M * T * M = M := by
  obtain ⟨Q,d,hq,he⟩ := eigenbasis M hm
  let D := Matrix.diagonal fun i => (d i)⁻¹
  have hd : Matrix.diagonal d * D * Matrix.diagonal d = Matrix.diagonal d := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    simp
  refine ⟨Q * D * Qᵀ,?_⟩
  have hf := undo_rotation Q hq M
  rw [he] at hf
  rw [← hf]
  simp only [Matrix.mul_assoc,hq.cancel]
  rw [← Matrix.mul_assoc (Matrix.diagonal d) D,
    ← Matrix.mul_assoc (_ * D),hd]

end Subthree.Frob.Loeb
