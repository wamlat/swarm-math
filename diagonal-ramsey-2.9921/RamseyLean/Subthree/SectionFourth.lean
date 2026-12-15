import Subthree.PadEvaluation

/-! The mean fourth power of the Schatten norm is unchanged by transposition, padding or choosing the other orientation of a section. -/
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
  {U H : Type} [Fintype U] [Fintype H]

open Padded
variable [DecidableEq H] [DecidableEq U] {E : I ↪ H} {F : J ↪ U}

def quartic (μ : Weights W) (M : W → Matrix I J ℝ) :=
  μ.mean fun i => ‖M i * (M i)ᵀ‖^2

lemma quartic_transpose (μ : Weights W) (M : W → Matrix I J ℝ) :
    quartic μ (fun i => (M i)ᵀ) = quartic μ M := by
  unfold quartic
  apply congrArg μ.mean
  funext i
  rw [Matrix.transpose_transpose,gram_norm (M i)]

lemma quartic_pad (μ : Weights W) (M : W → Matrix I J ℝ) (E : J ↪ H) :
    quartic μ (fun i => M i * slot E) = quartic μ M := by
  simp only [quartic,Padded.kernel]

omit [Fintype J] [Fintype K] in
lemma section_flip (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (u : Vec I) :
    sectionMat μ n x z y u = (sectionMat μ n x y z u)ᵀ := by
  ext k j
  change ((form μ n x z y)ᵀ*u) (k,j) () = ((form μ n x y z)ᵀ*u) (j,k) ()
  simp only [Matrix.mul_apply,Matrix.transpose_apply,form_flip μ n x z y]

lemma section_strength (μ : Weights W) (n : ℝ) (x w : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) :
    quartic μ (fun i => sectionMat μ n x y z (w i)) = strength μ (family μ n x y z) w := rfl

lemma strength_flip (μ : Weights W) (n : ℝ) (x w : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) :
    strength μ (family μ n x z y) w = strength μ (family μ n x y z) w := by
  rw [← section_strength,← section_strength]
  simp only [section_flip μ n x y z,quartic_transpose]

end Localize

end Residual

end Subthree.Frob
