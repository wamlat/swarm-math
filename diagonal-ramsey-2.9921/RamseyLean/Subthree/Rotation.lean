import Subthree.OperatorMatrix

/-! Orthogonal changes of coordinates and a real spectral basis of a
finite Gram matrix. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq J] {Q : Matrix J J ℝ}

structure Orth (Q : Matrix J J ℝ) : Prop where
  left : Qᵀ * Q = 1
  right : Q * Qᵀ = 1

namespace Orth
variable (hq : Orth Q)
include hq

lemma transpose : Orth Qᵀ := by
  constructor <;> rw [Matrix.transpose_transpose]
  · exact hq.right
  exact hq.left

omit [Fintype K] in
lemma cancel (X : Matrix J K ℝ) : Qᵀ * (Q * X) = X := by
  rw [← Matrix.mul_assoc,hq.left,Matrix.one_mul]

lemma norm_left (X : Matrix J K ℝ) : ‖Q*X‖ = ‖X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
    move_left,hq.cancel,real_inner_self_eq_norm_sq]

lemma norm_right (X : Matrix I J ℝ) : ‖X*Q‖ = ‖X‖ := by
  rw [← Matrix.frobenius_norm_transpose,Matrix.transpose_mul,hq.transpose.norm_left,
    Matrix.frobenius_norm_transpose]

lemma isometry : Op Q 1 := by
  intro K _ X
  rw [hq.norm_left,one_mul]

lemma rotate {A : Matrix J J ℝ} {c : ℝ} (hc : 0 ≤ c) (ha : Op A c) :
    Op (Qᵀ*A*Q) c := by
  intro K _ X
  simpa only [one_mul,mul_one] using
    Op.trans (Op.trans hq.transpose.isometry zero_le_one ha) (by simpa using hc) hq.isometry X

lemma rotate_diff (A B : Matrix J J ℝ) :
    ‖Qᵀ*A*Q - Qᵀ*B*Q‖ = ‖A-B‖ := by
  rw [← Matrix.sub_mul,← Matrix.mul_sub,hq.norm_right,hq.transpose.norm_left]

omit hq [DecidableEq J] in
lemma rotate_gram (Q : Matrix J J ℝ) (A : Matrix I J ℝ) :
    (A*Q)ᵀ*(A*Q) = Qᵀ*(Aᵀ*A)*Q := by
  rw [Matrix.transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

end Orth

theorem eigenbasis (S : Matrix J J ℝ) (hs : S.IsHermitian) :
    ∃ (Q : Matrix J J ℝ) (d : J → ℝ), Orth Q ∧ Qᵀ*S*Q = Matrix.diagonal d := by
  let U := hs.eigenvectorUnitary
  let Q : Matrix J J ℝ := U.val
  have hl : Qᵀ*Q = 1 := by
    simpa only [Q,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      using U.property.1
  have hr : Q*Qᵀ = 1 := by
    simpa only [Q,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      using U.property.2
  have he : S = Q * Matrix.diagonal hs.eigenvalues * Qᵀ := by
    have hh := hs.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hh
    exact hh
  refine ⟨Q,hs.eigenvalues,⟨hl,hr⟩,?_⟩
  conv_lhs => arg 1; arg 2; rw [he]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hl,Matrix.one_mul,Matrix.mul_assoc,hl,Matrix.mul_one]

theorem gram_basis (A : Matrix I J ℝ) :
    ∃ (Q : Matrix J J ℝ) (d : J → ℝ), Orth Q ∧
      (A*Q)ᵀ*(A*Q) = Matrix.diagonal d ∧ ∀ j, 0 ≤ d j := by
  have hs : (Aᵀ*A).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self A
  obtain ⟨Q,d,hq,he⟩ := eigenbasis _ hs
  rw [← Orth.rotate_gram] at he
  refine ⟨Q,d,hq,he,?_⟩
  intro j
  rw [← Matrix.diagonal_apply_eq d j,← he,col_norm]
  exact sum_nonneg fun _ _ => sq_nonneg _

end Subthree.Frob
