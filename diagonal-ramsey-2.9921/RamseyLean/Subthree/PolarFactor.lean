import Subthree.SingleGram

/-! A partial isometry from the polar decomposition. Its initial
and final positive factors share a common rectangular factorization. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq J] {T : Matrix I J ℝ} {d : J → ℝ}

omit [Fintype J] in
lemma zero_column (hd : Tᵀ*T = Matrix.diagonal d) {j : J} (h : d j = 0) (i : I) : T i j = 0 := by
  have he : (T i j)^2 ≤ ∑ l, (T l j)^2 :=
    single_le_sum (f := fun l => (T l j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [← col_norm,hd,Matrix.diagonal_apply_eq,h] at he
  nlinarith only [he]

lemma polar_columns (hd : Tᵀ*T = Matrix.diagonal d) (hp : ∀ i, 0 ≤ d i) :
    ∃ P : Matrix I J ℝ, Op P 1 ∧ P * Matrix.diagonal (fun j => √(d j)) = T ∧
      Pᵀ*T = Matrix.diagonal (fun j => √(d j)) := by
  let e i := (√(d i))⁻¹
  refine ⟨T*Matrix.diagonal e,?_,?_,?_⟩
  · have ho : Op ((T*Matrix.diagonal e)ᵀ*(T*Matrix.diagonal e)) 1 := by
      rw [scaled_gram hd]
      exact Op.diag zero_le_one (fun j => (sqrt_test (hp j)).2)
    intro K _ Y
    simpa only [Real.sqrt_one] using Op.of_gram zero_le_one ho Y
  · ext i j
    rw [Matrix.mul_diagonal,Matrix.mul_diagonal]
    rcases (hp j).eq_or_lt with hz|hj
    · rw [zero_column hd hz.symm,zero_mul,zero_mul]
    rw [mul_assoc,show e j = (√(d j))⁻¹ from rfl,inv_mul_cancel₀
      (Real.sqrt_pos.mpr hj).ne',mul_one]
  rw [Matrix.transpose_mul,Matrix.diagonal_transpose,Matrix.mul_assoc,hd,Matrix.diagonal_mul_diagonal]
  congr 1
  exact funext fun j => (mul_comm _ _).trans (sqrt_test (hp j)).1

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem polar (T : Matrix I J ℝ) :
    ∃ (P : Matrix I J ℝ) (H : Matrix J J ℝ),
      Op P 1 ∧ P*(Pᵀ*T) = T ∧ Pᵀ*T = H*Hᵀ := by
  classical
  obtain ⟨Q,d,hq,hd,hp⟩ := gram_basis T
  obtain ⟨V,hv,he,hh⟩ := polar_columns hd hp
  let u j := √(√(d j))
  refine ⟨V*Qᵀ,Q*Matrix.diagonal u,?_,?_,?_⟩
  · intro K _ X
    simpa only [mul_one] using Op.trans hv zero_le_one hq.transpose.isometry X
  · have ht : Vᵀ*T = Matrix.diagonal (fun j => √(d j)) * Qᵀ := by
      rw [← hh,← Matrix.mul_assoc,Matrix.mul_assoc _ Q Qᵀ,hq.right,Matrix.mul_one]
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc Q,ht,
        Matrix.mul_assoc V,hq.cancel,← Matrix.mul_assoc,he,Matrix.mul_assoc,hq.right,Matrix.mul_one]
  have hu : Matrix.diagonal u * Matrix.diagonal u = Matrix.diagonal fun j => √(d j) := by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ => Real.mul_self_sqrt (Real.sqrt_nonneg _))
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc Q,
      Matrix.transpose_mul,Matrix.diagonal_transpose,Matrix.mul_assoc Q,
      ← Matrix.mul_assoc (Matrix.diagonal u),hu,← hh,← Matrix.mul_assoc Vᵀ,
      Matrix.mul_assoc _ Q Qᵀ,hq.right,Matrix.mul_one]

end Subthree.Frob
