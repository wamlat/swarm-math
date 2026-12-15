import Subthree.FlipSplit

/-! The matrix obtained by fixing a vector is the array of all responses of a rectangular matrix family. -/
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

def family (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K)
    (k : K) : Matrix J I ℝ :=
  Matrix.of fun j i => form μ n x y z i (j,k)

omit [Fintype I] [Fintype J] [Fintype K] in
lemma family_table (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K) :
    table (family μ n x y z) = (form μ n z y x)ᵀ := by
  ext ⟨j,i⟩ k
  change form μ n x y z i (j,k) = form μ n z y x k (j,i)
  rw [form_rotate μ n x y z,form_flip μ n z x y]

omit [Fintype J] [Fintype K] in
lemma family_apply (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K)
    (u : Vec I) :
    applyAll (family μ n x y z) u = sectionMat μ n x y z u := rfl

omit [Fintype I] [Fintype J] [Fintype K] in
lemma family_swap (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K) :
    (fun k => (family μ n x y z k)ᵀ) = family μ n y x z := by
  funext k
  ext i j
  change form μ n x y z i (j,k) = form μ n y x z j (i,k)
  rw [form_entry,form_entry]
  simp only [mul_left_comm (x _ i ())]

end Localize

end Residual

end Subthree.Frob
