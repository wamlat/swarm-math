import Subthree.GeometricCode

/-! The probability-weighted Gaussian kernel and its exact countable column expansion. -/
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

variable {x : W → Vec I} {y : W → Vec J} {z : W → Vec K}

def gauss (μ : Weights W) (x : W → Vec I) (ℓ : ℝ) : Matrix W W ℝ :=
  Matrix.of fun i j => √(μ.mass i)*√(μ.mass j)*exp (-(‖x i-x j‖^2)/(2*ℓ))

lemma gauss_diag (μ : Weights W) (x : W → Vec I) (ℓ : ℝ) (i : W) :
    gauss μ x ℓ i i = μ.mass i := by
  simp [gauss,Real.mul_self_sqrt (μ.nonneg i)]

def feature (μ : Weights W) (x : W → Vec I) (ℓ : ℝ) (k : I → ℕ) (i : W) :=
  √(μ.mass i)*coherent ((√ℓ)⁻¹ • x i) k

lemma scale_norm (hl : 0 < ℓ) (u : Vec I) :
    ‖(√ℓ)⁻¹ • u‖^2 = ‖u‖^2/ℓ := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hl.le,
    div_eq_inv_mul]

lemma gauss_expansion (μ : Weights W) (x : W → Vec I) (hl : 0 < ℓ) :
    Expansion (gauss μ x ℓ) (feature μ x ℓ) := by
  intro i j
  have hu := (coherent_pair ((√ℓ)⁻¹ • x i) ((√ℓ)⁻¹ • x j)).mul_left
    (√(μ.mass i)*√(μ.mass j))
  rw [← smul_sub,scale_norm hl,show -(‖x i-x j‖^2/ℓ)/2 = -(‖x i-x j‖^2)/(2*ℓ) by ring] at hu
  convert hu using 1
  · funext k
    exact mul_mul_mul_comm _ _ _ _
  rfl


end Coupling

end Subthree.Frob
