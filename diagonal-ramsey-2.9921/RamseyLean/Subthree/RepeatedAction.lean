import Subthree.FormTest

/-! The three successive tensor evaluations exchange a test vector for the squared length of the preceding output. -/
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

def firstStep (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (i : W) :=
  act (form μ n x x y) (x i) (y i)

def secondStep (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (i : W) :=
  act (form μ n y x x) (x i) (firstStep μ n x y i)

def lastStep (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (i : W) :=
  act (form μ n x x y) (firstStep μ n x y i) (secondStep μ n x y i)

lemma first_test :
    μ.mean (fun i => ⟪x i,firstStep μ n x y i⟫) = n*mixedThird μ x y := by
  simp only [firstStep,form_test,Weights.mean_scale,mixedThird,Weights.avg_rows,kernel,sq,mul_assoc]

lemma second_test (i : W) :
    ⟪y i,secondStep μ n x y i⟫ = ‖firstStep μ n x y i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,secondStep,form_test]
  conv_rhs => rhs; unfold firstStep
  rw [form_test]
  congr 2
  funext j
  ring

lemma last_test (i : W) :
    ⟪x i,lastStep μ n x y i⟫ = ‖secondStep μ n x y i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,lastStep,form_test]
  conv_rhs => rhs; unfold secondStep
  rw [form_test]
  congr 2
  funext j
  ring

end Localize

end Residual

end Subthree.Frob
