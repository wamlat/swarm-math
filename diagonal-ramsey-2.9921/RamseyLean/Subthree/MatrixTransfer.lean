import Subthree.CapPower

/-! The positive map induced by the rectangular family and its adjoint with respect to the Frobenius pairing. -/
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

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

def transfer (A : K → Matrix J I ℝ) (X : Matrix I I ℝ) :=
  ∑ k, A k * X * (A k)ᵀ

def pull (A : K → Matrix J I ℝ) (U : Matrix J J ℝ) :=
  transfer (fun k => (A k)ᵀ) U

lemma transfer_pair (A : K → Matrix J I ℝ) (X : Matrix I I ℝ) (U : Matrix J J ℝ) :
    ⟪transfer A X,U⟫ = ⟪X,pull A U⟫ := by
  rw [transfer,pull,transfer,sum_inner,inner_sum]
  apply sum_congr rfl
  intro k _
  rw [move_right,move_left,Matrix.transpose_transpose,← Matrix.mul_assoc]

omit [Fintype J] in
lemma transfer_vec (A : K → Matrix J I ℝ) (X : Matrix I I ℝ) :
    vectorize (transfer A X) = liftFamily A * vectorize X := by
  have hh : Quad.flatten (liftFamily A * vectorize X) = transfer A X := family_action A _
  exact (congrArg vectorize hh).symm

omit [Fintype I] [Fintype J] in
lemma lift_transpose (A : K → Matrix J I ℝ) :
    liftFamily (fun k => (A k)ᵀ) = (liftFamily A)ᵀ := by
  simp only [liftFamily,Matrix.transpose_sum,Quad.kron_transpose]

omit [Fintype I] in
lemma pull_vec (A : K → Matrix J I ℝ) (U : Matrix J J ℝ) :
    vectorize (pull A U) = (liftFamily A)ᵀ * vectorize U := by
  rw [pull,transfer_vec,lift_transpose]

omit [Fintype J] in
lemma output_vec (A : K → Matrix J I ℝ) (v : Vec I) :
    vectorize (output A v) = liftFamily A * prodVec v v :=
  (congrArg vectorize (lift_dyad A v)).symm

end Localize

end Residual

end Subthree.Frob
