import Subthree.EighthMoment

/-! Read a contraction against quadratic features as a family of two-slot tensor tests. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

def testRows (D : Matrix L (I × I) ℝ) (l : L) : Vec (Bool → I) :=
  pull (Equiv.boolArrowEquivProd I) (Tensor.vec (D l))

lemma testRows_frame {D : Matrix L (I × I) ℝ} (h : Op D 1) :
    Frame (testRows D) := by
  apply Frame.pulled (X := fun l => Tensor.vec (D l))
  intro v
  have ht := pow_le_pow_left₀ (norm_nonneg _) (h v) 2
  rw [one_mul,squares (D * v)] at ht
  simpa only [entries,Tensor.vec,Matrix.of_apply,Matrix.mul_apply] using ht

omit [Fintype L] in
lemma testRows_read (D : Matrix L (I × I) ℝ) (l : L) (z : Vec I) :
    ⟪testRows D l,word (fun _ : Bool => z)⟫ =
    ∑ j : I × I, D l j * (z j.1 () * z j.2 ()) := by
  rw [entries,← (Equiv.boolArrowEquivProd I).sum_comp]
  refine sum_congr rfl fun t _ => ?_
  change _ * (∏ b : Bool, z (t b) ()) = D l _ * (z (t false) () * z (t true) ())
  rw [Fintype.prod_bool,mul_comm (z (t true) ())]
  rfl

lemma dual_test (μ : Weights W) (x : W → Vec I) (f : W → L → ℝ)
    (D : Matrix L (I × I) ℝ) :
    ⟪(features μ x x)ᵀ * rows μ f,Dᵀ⟫ =
      μ.mean (fun w => ∑ l, f w l * ⟪testRows D l,word (fun _ : Bool => x w)⟫) := by
  rw [move_left,Matrix.transpose_transpose,inner_entries,Weights.mean]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [testRows_read,Matrix.mul_apply,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply,feature_entry,rows,Matrix.of_apply]
  calc
    _ = (√(μ.mass w))^2 * (f w l * (D l j * (x w j.1 () * x w j.2 ()))) := by ring
    _ = _ := by rw [Real.sq_sqrt (μ.nonneg _)]

end Quad
end Subthree.Frob
