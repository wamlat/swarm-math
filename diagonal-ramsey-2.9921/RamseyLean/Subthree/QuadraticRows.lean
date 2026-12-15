import Subthree.KroneckerBound

/-! Matrices of quadratic row features. Their row kernels are
products of two inner products with the original probability weights. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

def features (μ : Weights W) (x y : W → Vec I) : Matrix W (I × I) ℝ :=
  rows μ fun w j => x w j.1 () * y w j.2 ()

omit [Fintype I] in
lemma feature_entry (w : W) (j : I × I) :
    features μ x y w j = √(μ.mass w) * (x w j.1 () * y w j.2 ()) := rfl

omit [Fintype W] in
lemma feature_sum (z t : Vec I) (a b : Vec I) :
    (∑ j : I × I, (z j.1 () * t j.2 ()) * (a j.1 () * b j.2 ())) = ⟪z,a⟫ * ⟪t,b⟫ := by
  rw [Fintype.sum_prod_type,entries,entries,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

lemma feature_kernel (μ : Weights W) (x y a b : W → Vec I) :
    features μ x y * (features μ a b)ᵀ =
      encode μ μ (fun i j => ⟪x i,a j⟫ * ⟪y i,b j⟫) := by
  ext i j
  rw [Matrix.mul_apply,encode,Matrix.of_apply,← feature_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [Matrix.transpose_apply,feature_entry,feature_entry,mul_mul_mul_comm]

omit [Fintype J] in
lemma features_map (μ : Weights W) (x y : W → Vec I) (M N : Matrix J I ℝ) :
    features μ x y * (kron M N)ᵀ = features μ (fun w => M*x w) (fun w => N*y w) := by
  ext w p
  rw [Matrix.mul_apply,Fintype.sum_prod_type,feature_entry]
  simp only [Matrix.transpose_apply,feature_entry,Matrix.mul_apply,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change √(μ.mass w) * (x w i () * y w j ()) * (M p.1 i * N p.2 j) =
    √(μ.mass w) * (M p.1 i * x w i () * (N p.2 j * y w j ()))
  ring

lemma Extracts.square (h : Extracts x y) (μ : Weights W) :
    Padded.Recovers (features μ x x) (features μ y y) := by
  obtain ⟨M,hm,hx⟩ := h
  have hu : Op (kron M M)ᵀ (1*1) := Op.transpose (kron_op hm hm zero_le_one zero_le_one)
    (mul_nonneg zero_le_one zero_le_one)
  refine ⟨(kron M M)ᵀ,fun X => by simpa only [mul_one] using hu X,?_⟩
  rw [features_map]
  simp only [hx]

end Quad
end Subthree.Frob
