import Subthree.GaussianInformation

/-! A test solving the Sylvester equation for a commutator, including a singular positive matrix. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

variable [DecidableEq W] {A : Axes W} {e : W → ℝ}

lemma add_entry (A : Axes W) (e : W → ℝ) (Z : Matrix W W ℝ) (i j : W) :
    (A.Qᵀ*(A.mat e*Z+Z*A.mat e)*A.Q) i j = (e i+e j)*(A.Qᵀ*Z*A.Q) i j := by
  rw [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc A.Qᵀ (A.mat e),A.left,
    Matrix.mul_assoc (Matrix.diagonal e),Matrix.mul_assoc (Matrix.diagonal e),
    ← Matrix.mul_assoc A.Qᵀ Z (A.mat e),Matrix.mul_assoc (A.Qᵀ*Z),A.right,
    ← Matrix.mul_assoc (A.Qᵀ*Z) A.Q,Matrix.add_apply,
    Matrix.diagonal_mul,Matrix.mul_diagonal,add_mul,mul_comm (e j)]

lemma sylvester_axes (A : Axes W) (he : ∀ i, 0 ≤ e i) (X : Matrix W W ℝ) :
    ∃ Z, A.mat e*Z+Z*A.mat e = A.mat e*X-X*A.mat e := by
  let Y := Matrix.of fun i j => (e i-e j)*(A.Qᵀ*X*A.Q) i j/(e i+e j)
  let Z := A.Q*Y*A.Qᵀ
  have hz : A.Qᵀ*Z*A.Q = Y := by
    unfold Z
    rw [Matrix.mul_assoc A.Q Y,A.ortho.cancel,Matrix.mul_assoc,
      A.ortho.left,Matrix.mul_one]
  refine ⟨Z,?_⟩
  have hh : A.Qᵀ*(A.mat e*Z+Z*A.mat e)*A.Q =
      A.Qᵀ*(A.mat e*X-X*A.mat e)*A.Q := by
    ext i j
    rw [add_entry,A.multiply,hz,show Y i j = _ from Matrix.of_apply _ _ _]
    by_cases h : e i+e j = 0
    · have hi : e i-e j = 0 := by linarith only [h,he i,he j]
      rw [hi,h,zero_mul,zero_mul]
    exact mul_div_cancel₀ _ h
  have hu := congrArg (fun M : Matrix W W ℝ => A.Q*M*A.Qᵀ) hh
  simpa only [← Matrix.mul_assoc,A.ortho.right,Matrix.one_mul,
    Matrix.mul_assoc _ A.Q A.Qᵀ,Matrix.mul_one] using hu


end Coupling

end Subthree.Frob
