import Subthree.SupportedCut

/-! The two-coordinate input of a tensor split transforms by the Kronecker product. -/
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

def prodVec (u : Vec I) (v : Vec J) := box (Equiv.refl (I × J)) u v

def productRows (x : W → Vec I) (y : W → Vec J) (i : W) := prodVec (x i) (y i)

omit [Fintype W] in
lemma product_kernel (x : W → Vec I) (y : W → Vec J) (i j : W) :
    kernel (productRows x y) i j = kernel x i j * kernel y i j :=
  box_inner _ _ _ _ _

omit [Fintype K] [Fintype L] in
lemma kron_product (A : Matrix K I ℝ) (B : Matrix L J ℝ) (u : Vec I) (v : Vec J) :
    Quad.kron A B * prodVec u v = prodVec (A*u) (B*v) := by
  ext ⟨k,l⟩ t
  cases t
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,prodVec,box,Tensor.vec,Matrix.of_apply,
    Equiv.refl_symm,Equiv.refl_apply,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change A k i * B l j * (u i () * v j ()) = A k i * u i () * (B l j * v j ())
  ring

omit [Fintype W] [Fintype K] [Fintype L] in
lemma prod_map (A : Matrix K I ℝ) (B : Matrix L J ℝ) (x : W → Vec I) (y : W → Vec J) :
    productRows (projectRows A x) (projectRows B y) =
      projectRows (Quad.kron A B) (productRows x y) :=
  funext fun i => (kron_product A B (x i) (y i)).symm

end Localize

end Residual

end Subthree.Frob
