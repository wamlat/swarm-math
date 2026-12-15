import Subthree.ClosedInsertion

/-! In two different eigenbases the intertwining identity becomes
an equality of scalars times an entry. It is preserved by applying
the same scalar function on the two spectra. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq J]

variable [DecidableEq I]
namespace Axes
variable (p : Axes I) (q : Axes J)

lemma multiply (d : I → ℝ) (e : J → ℝ) (T : Matrix I J ℝ) (i : I) (j : J) :
    (p.Qᵀ * (p.mat d * T - T * q.mat e) * q.Q) i j =
      (d i-e j) * (p.Qᵀ*T*q.Q) i j := by
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc p.Qᵀ (p.mat d),left,
    Matrix.mul_assoc (Matrix.diagonal d),Matrix.mul_assoc (Matrix.diagonal d),
    ← Matrix.mul_assoc p.Qᵀ T (q.mat e),Matrix.mul_assoc (p.Qᵀ*T),right,
    ← Matrix.mul_assoc (p.Qᵀ*T) q.Q,
    Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,sub_mul,mul_comm (e j)]

lemma intertwine {d : I → ℝ} {e : J → ℝ} {T : Matrix I J ℝ}
    (h : p.mat d * T = T * q.mat e) (f : ℝ → ℝ) :
    p.mat (fun i => f (d i)) * T = T * q.mat (fun j => f (e j)) := by
  have he : p.Qᵀ * (p.mat (fun i => f (d i)) * T - T * q.mat (fun j => f (e j))) * q.Q = 0 := by
    ext i j
    rw [multiply,Matrix.zero_apply]
    have he' := p.multiply q d e T i j
    rw [h,sub_self,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply] at he'
    rcases mul_eq_zero.mp he'.symm with hz|hz
    · rw [sub_eq_zero.mp hz,sub_self,zero_mul]
    rw [hz,mul_zero]
  apply sub_eq_zero.mp
  have hz := congrArg (fun X : Matrix I J ℝ => p.Q * X * q.Qᵀ) he
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,p.ortho.right,Matrix.one_mul,
    Matrix.mul_assoc,q.ortho.right,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] at hz

end Axes
end Subthree.Frob
