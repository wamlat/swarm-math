import Subthree.BoundedAndSeparate
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Real orthogonal spectral coordinates. Work throughout with
square matrices over finite types, allowing empty index sets. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq J]

structure Axes (J : Type) [Fintype J] [DecidableEq J] where
  Q : Matrix J J ℝ
  ortho : Orth Q

namespace Axes
variable (q : Axes J)

def mat (d : J → ℝ) := q.Q * Matrix.diagonal d * q.Qᵀ

lemma symm (d : J → ℝ) : (q.mat d)ᵀ = q.mat d := by
  rw [mat,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.diagonal_transpose,Matrix.mul_assoc]

lemma diag (d : J → ℝ) : q.Qᵀ * q.mat d * q.Q = Matrix.diagonal d := by
  rw [mat,← Matrix.mul_assoc,q.ortho.cancel,Matrix.mul_assoc,q.ortho.left,Matrix.mul_one]

lemma expand {M : Matrix J J ℝ} {d : J → ℝ} (h : q.Qᵀ*M*q.Q = Matrix.diagonal d) :
    q.mat d = M := by
  rw [mat,← h,← Matrix.mul_assoc,← Matrix.mul_assoc,q.ortho.right,
    Matrix.one_mul,Matrix.mul_assoc,q.ortho.right,Matrix.mul_one]

lemma one : q.mat (fun _ => 1) = 1 := by
  rw [mat,Matrix.diagonal_one,Matrix.mul_one,q.ortho.right]

lemma add (d e : J → ℝ) :
    q.mat (fun i => d i + e i) = q.mat d + q.mat e := by
  simp only [mat,← Matrix.diagonal_add,Matrix.mul_add,Matrix.add_mul]

lemma sub (d e : J → ℝ) :
    q.mat (fun i => d i - e i) = q.mat d - q.mat e := by
  simp only [mat,← Matrix.diagonal_sub,Matrix.mul_sub,Matrix.sub_mul]

lemma smul (a : ℝ) (d : J → ℝ) :
    q.mat (fun i => a * d i) = a • q.mat d := by
  rw [show (fun i => a*d i) = a • d from rfl,mat,mat,Matrix.diagonal_smul,
    Matrix.mul_smul,Matrix.smul_mul]

lemma mul (d e : J → ℝ) :
    q.mat (fun i => d i * e i) = q.mat d * q.mat e := by
  unfold mat
  rw [Matrix.mul_assoc (q.Q*Matrix.diagonal d),← Matrix.mul_assoc q.Qᵀ,
    q.ortho.cancel,← Matrix.mul_assoc,Matrix.mul_assoc q.Q (Matrix.diagonal d) (Matrix.diagonal e),
    Matrix.diagonal_mul_diagonal]

lemma operator {c : ℝ} {d : J → ℝ} (hc : 0 ≤ c) (h : ∀ i, |d i| ≤ c) :
    Op (q.mat d) c := by
  intro K _ X
  simpa only [mat,Matrix.transpose_transpose] using
    q.ortho.transpose.rotate hc (Op.diag hc h) X

lemma entries {c : ℝ} {d : J → ℝ} (hc : 0 ≤ c) (h : Op (q.mat d) c) (j : J) :
    |d j| ≤ c := by
  have he := Op.entry (q.ortho.rotate hc h) j j
  rwa [diag,Matrix.diagonal_apply_eq] at he

lemma norm_sq (d : J → ℝ) : ‖q.mat d‖^2 = ∑ i, (d i)^2 := by
  rw [mat,q.ortho.transpose.norm_right,q.ortho.norm_left,diag_norm]

lemma trace (d : J → ℝ) : (q.mat d).trace = ∑ i, d i := by
  rw [mat,Matrix.trace_mul_comm,q.ortho.cancel,Matrix.trace_diagonal]

end Axes

theorem axes (T : Matrix J J ℝ) (h : Tᵀ = T) : ∃ (q : Axes J) (d : J → ℝ), q.mat d = T := by
  obtain ⟨Q,d,hq,he⟩ := eigenbasis T (by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial,h])
  exact ⟨⟨Q,hq⟩,d,Axes.expand _ he⟩

end Subthree.Frob
