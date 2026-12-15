import Subthree.LinearExpansion

/-! On a graph column the linear observable is exactly a product of three weighted kernels. -/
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

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

def projected (x : W → Vec I) (F : Matrix I I ℝ) := kernel fun w => F*x w

def product (K : W → W → ℝ) (i j : W) := K i j * kernel D.z i j

def gain (n : ℝ) (K : W → W → ℝ) (w i : W) :=
  n * Weighted.comp μ (D.product K) K w i

def q₀ (n : ℝ) (T : W → V → ℝ) := Weighted.comp μ (D.gain n (kernel x)) T

omit [DecidableEq W] [DecidableEq I] [Fintype V] in
lemma projected_response (μ : Weights W) (x : W → Vec I) (T : W → V → ℝ)
    (hf : IsProj F) (j : W) (y : V) :
    ⟪x j,F*response μ x T y⟫ = Weighted.comp μ (projected x F) T j y := by
  rw [real_inner_comm,move_left,hf.symm,real_inner_comm,response,moment_test,Weighted.comp]
  simp only [projected,projected_kernel x hf,real_inner_comm (x _) (F*x j),mul_comm (T _ _)]

omit [Fintype V] in
lemma linear_kernel (hn : 0 ≤ n) (hf : IsProj F) (T : W → V → ℝ) (w : W) (y : V) :
    D.linear n F w (response μ x T y) =
      Weighted.comp μ (D.gain n (projected x F)) T w y := by
  rw [D.linear_expansion hn hf,Weighted.comp]
  simp only [projected_response μ x T hf,gain,product,Weighted.comp,
    projected,projected_kernel x hf,← Weights.mean_right,← Weights.mean_scale]
  rw [Weights.mean_comm]
  simp only [mul_assoc]


end Band

end Residual

end Subthree.Frob
