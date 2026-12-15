import Subthree.MatrixPolynomial

/-! Attach another matrix factor along one index and expose the remaining labels. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

variable {Y : L → Matrix I V ℝ} {K₂ : ℝ}

def connect (A : K → Matrix J I ℝ) (Y : L → Matrix I V ℝ) (p : K × L) : Matrix J V ℝ :=
  A p.1 * Y p.2

def fibre (v : Vec (K × L)) (k : K) : Vec L := Tensor.vec fun l => v (k,l) ()

omit [Fintype J] [Fintype V] in
lemma linear_connect (A : K → Matrix J I ℝ) (Y : L → Matrix I V ℝ) (v : Vec (K × L)) :
    linear (connect A Y) v = ∑ k, A k * linear Y (fibre v k) := by
  simp only [linear,connect,Fintype.sum_prod_type,Matrix.mul_sum,fibre,Tensor.vec,Matrix.of_apply,
    Matrix.mul_smul]

omit [Fintype J] [Fintype V] in
lemma connect_product (A : K → Matrix J I ℝ) (Y : L → Matrix I V ℝ) (v : Vec K) (w : Vec L) :
    linear (connect A Y) (prodVec v w) = linear A v * linear Y w := by
  rw [linear_connect,linear,Matrix.sum_mul]
  apply sum_congr rfl
  intro k _
  have he : linear Y (fibre (prodVec v w) k) = v k () • linear Y w := by
    simp only [linear,fibre,prodVec,box,Tensor.vec,Matrix.of_apply,Equiv.refl_symm,
      Equiv.refl_apply,smul_sum,smul_smul]
  rw [he,Matrix.mul_smul,Matrix.smul_mul]

end Localize

end Residual

end Subthree.Frob
