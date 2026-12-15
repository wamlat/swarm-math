import Subthree.Rotation

/-! Diagonal operator estimates and testing an entry on a coordinate vector. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma entry_le (A : Matrix I J ℝ) (i : I) (j : J) : |A i j| ≤ ‖A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,norm_square]
  apply le_trans (single_le_sum (f := fun k => (A i k)^2)
    (fun k _ => sq_nonneg _) (mem_univ j))
  exact single_le_sum (f := fun l => ∑ k, (A l k)^2)
    (fun l _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)

lemma Op.entry {A : Matrix I J ℝ} {c : ℝ} (h : Op A c) (i : I) (j : J) : |A i j| ≤ c := by
  classical
  let X : Matrix J Unit ℝ := Matrix.single j () 1
  have hn : ‖X‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [norm_square,X,Matrix.single_apply,ite_pow]
  have he := (entry_le (A*X) i ()).trans (h X)
  rw [hn,mul_one] at he
  simpa only [X,Matrix.mul_single_apply_same,mul_one] using he

lemma diag_le (A : Matrix J J ℝ) : ∑ i, (A i i)^2 ≤ ‖A‖^2 := by
  rw [norm_square]
  exact sum_le_sum fun i _ => single_le_sum (f := fun j => (A i j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

variable [DecidableEq J]

lemma diag_norm (d : J → ℝ) : ‖Matrix.diagonal d‖^2 = ∑ i, (d i)^2 := by
  rw [norm_square]
  simp [Matrix.diagonal_apply,ite_pow]

lemma Op.diag {d : J → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |d i| ≤ c) :
    Op (Matrix.diagonal d) c := by
  intro K _ X
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_square,mul_pow,norm_square,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Matrix.diagonal_mul,mul_pow]
  have hi := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  rw [sq_abs] at hi
  exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)

omit [DecidableEq J] in
lemma Op.of_gram {A : Matrix I J ℝ} {c : ℝ} (hc : 0 ≤ c) (h : Op (Aᵀ*A) c) :
    Op A (√c) := by
  intro K _ X
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq,move_left,← Matrix.mul_assoc,mul_pow,Real.sq_sqrt hc]
  apply (inner_le _ _).trans
  exact (mul_le_mul_of_nonneg_left (h X) (norm_nonneg X)).trans_eq (by ring)

end Subthree.Frob
