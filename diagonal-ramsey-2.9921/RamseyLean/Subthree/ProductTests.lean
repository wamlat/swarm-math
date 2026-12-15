import Subthree.RegressionEffects

/-! Recover rectangular matrix products from tensor pairings against simple columns. -/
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


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

open Quad (flatten vectorize)
variable {U : Matrix (I × J) K ℝ} {v : Vec J} {u : Vec I}

def pack (X : Matrix I J ℝ) : Vec (I × J) := Tensor.vec fun p => X p.1 p.2

lemma pack_norm (X : Matrix I J ℝ) : ‖pack X‖ = ‖X‖ :=
  (flat_norm (Equiv.refl _) (pack X)).symm

lemma prod_test (w : Vec (I × J)) (u : Vec I) (v : Vec J) :
    ⟪w,prodVec u v⟫ = ⟪flatten w * v,u⟫ := box_test _ _ _ _

lemma prod_ext {v w : Vec (I × J)}
    (he : ∀ (x : Vec I) (y : Vec J), ⟪v,prodVec x y⟫ = ⟪w,prodVec x y⟫) : v = w := by
  have hh : flatten v = flatten w := by
    apply column_ext
    intro y
    apply vec_ext
    intro x
    rw [real_inner_comm,← prod_test,he,prod_test,real_inner_comm]
  exact congrArg pack hh

lemma left_transpose (U : Matrix (I × J) K ℝ) (v : Vec J) (z : Vec K) :
    (left U v)ᵀ*z = flatten (U*z)*v := by
  apply vec_ext
  intro w
  rw [← move_left,left_apply,move_left,Matrix.transpose_transpose,
    real_inner_comm,prod_test,real_inner_comm]

lemma right_transpose (U : Matrix (I × J) K ℝ) (u : Vec I) (z : Vec K) :
    (right U u)ᵀ*z = (flatten (U*z))ᵀ*u := by
  apply vec_ext
  intro w
  rw [← move_left,right_apply,move_left,Matrix.transpose_transpose,
    real_inner_comm,prod_test,move_left]


end Middle

end Localize

end Residual

end Subthree.Frob
