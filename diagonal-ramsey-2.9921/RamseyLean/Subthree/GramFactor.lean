import Subthree.GramDominance

/-! A finite-dimensional factorization by a contraction, including singular Gram matrices. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma Op.compose_one {A : Matrix I J ℝ} {B : Matrix J K ℝ} (h : Op A 1) (g : Op B 1) :
    Op (A*B) 1 := by
  intro L _ X
  simpa only [one_mul] using Op.trans h zero_le_one g X

lemma scaling_bound [DecidableEq K] (d : K → ℝ) :
    Op (Matrix.diagonal d * Matrix.diagonal (fun k => (d k)⁻¹)) 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  apply Op.diag zero_le_one
  intro i
  by_cases h : d i = 0 <;> simp [h]

theorem gram_factor {A : Matrix I K ℝ} {B : Matrix J K ℝ}
    (h : (Aᵀ*A-Bᵀ*B).PosSemidef) : ∃ M : Matrix J I ℝ, Op M 1 ∧ M*A = B := by
  classical
  obtain ⟨Q,d,hq,hd,hp⟩ := gram_basis A
  obtain ⟨P,ho,he,ht⟩ := polar_columns hd hp
  let e := fun j => √(d j)
  let C := Matrix.diagonal (fun j => (e j)⁻¹)
  let Z := Q*C*Pᵀ
  have ha : A*Z = P*(Matrix.diagonal e*C)*Pᵀ := by
    rw [show Z = Q*C*Pᵀ from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc A,← he,
      Matrix.mul_assoc P]
  have hu : Op (A*Z) 1 := by
    rw [ha]
    exact Op.compose_one (Op.compose_one ho (scaling_bound e)) (ho.transpose zero_le_one)
  refine ⟨B*Z,?_,?_⟩
  · intro L _ X
    rw [Matrix.mul_assoc]
    apply (gram_dominates h _).trans
    rw [← Matrix.mul_assoc]
    exact hu _
  have hs : A*(Z*(A*Q)) = A*Q := by
    rw [← Matrix.mul_assoc,ha,Matrix.mul_assoc _ Pᵀ,ht,Matrix.mul_assoc P]
    exact (congrArg (P * ·) (scaling_refl e)).trans he
  have hh := congrArg (· * Qᵀ) (gram_dominates_eq h hs)
  rwa [← Matrix.mul_assoc B Z,← Matrix.mul_assoc (B*Z),Matrix.mul_assoc _ Q,
    Matrix.mul_assoc B Q,hq.right,Matrix.mul_one,Matrix.mul_one] at hh

end Subthree.Frob
