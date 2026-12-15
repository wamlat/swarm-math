import Subthree.CountAverages

/-! Euclidean tensors as columns. Flattening is an isometry for any
identification of the coordinate set with a product. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
namespace Tensor

abbrev Vec (I : Type) := Matrix I Unit ℝ

def vec (f : I → ℝ) : Vec I := Matrix.of fun i _ => f i

lemma entries (x y : Vec I) : ⟪x,y⟫ = ∑ i, x i () * y i () := by
  simp [inner_entries]

lemma squares (x : Vec I) : ‖x‖^2 = ∑ i, (x i ())^2 := by
  simp [norm_square]

def flat (e : I × J ≃ K) (x : Vec K) : Matrix I J ℝ :=
  Matrix.of fun i j => x (e (i,j)) ()

def box (e : I × J ≃ K) (x : Vec I) (y : Vec J) : Vec K :=
  vec fun k => x (e.symm k).1 () * y (e.symm k).2 ()

lemma flat_inner (e : I × J ≃ K) (x y : Vec K) :
    ⟪flat e x,flat e y⟫ = ⟪x,y⟫ := by
  rw [entries,← e.sum_comp, Fintype.sum_prod_type]
  rfl

lemma flat_norm (e : I × J ≃ K) (x : Vec K) : ‖flat e x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, flat_inner]

omit [Fintype I] [Fintype J] [Fintype K] in
lemma box_flat (e : I × J ≃ K) (x : Vec I) (y : Vec J) :
    flat e (box e x y) = x*yᵀ := by
  ext i j
  simp [flat, box, vec, Matrix.mul_apply]

lemma box_test (e : I × J ≃ K) (z : Vec K) (x : Vec I) (y : Vec J) :
    ⟪z,box e x y⟫ = ⟪flat e z * y,x⟫ := by
  rw [← flat_inner e, box_flat, move_right]

lemma box_inner (e : I × J ≃ K) (x a : Vec I) (y b : Vec J) :
    ⟪box e x y,box e a b⟫ = ⟪x,a⟫ * ⟪y,b⟫ := by
  rw [← flat_inner e,box_flat,box_flat,inner_entries,entries,entries,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [Matrix.mul_apply]
  ring

lemma box_norm (e : I × J ≃ K) (x : Vec I) (y : Vec J) :
    ‖box e x y‖ = ‖x‖ * ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    ← real_inner_self_eq_norm_sq,box_inner, real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

end Tensor
end Subthree.Frob
