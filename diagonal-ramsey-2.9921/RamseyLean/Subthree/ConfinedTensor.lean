import Subthree.TwoProjections

/-! Compute the matrices of a tensor after projecting either of two slots. -/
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

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

omit [Fintype J] [Fintype K] in
lemma family_input (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (F : Matrix I I ℝ) (k : K) :
    (family μ n (projectRows F x) y z k)ᵀ = F*(family μ n x y z k)ᵀ := by
  ext i j
  change form μ n (projectRows F x) y z i (j,k) = _
  rw [form_left]
  rfl

omit [Fintype I] [Fintype K] in
lemma family_output (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (G : Matrix J J ℝ) (k : K) :
    family μ n x (projectRows G y) z k = G*family μ n x y z k := by
  rw [← family_swap μ n (projectRows G y) x z,← family_swap μ n y x z]
  exact family_input μ n y x z G k

omit [Fintype K] in
lemma confined_tensor (hf : IsProj F) (hg : IsProj G)
    (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K) :
    Confined (family μ n (projectRows F x) (projectRows G y) z) F G := by
  refine ⟨hf,hg,fun k => ?_,fun k => ?_⟩
  · rw [← family_input,project_twice,hf.square]
  · rw [← family_output,project_twice,hg.square]

omit [Fintype K] in
lemma family_image (hp : IsProj P)
    (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (Q : Matrix J J ℝ) (k : K) :
    family μ n (projectRows P x) (projectRows Q y) z k = Q*(family μ n x y z k * P) := by
  have hh := congrArg transpose (family_input μ n x y z P k)
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_transpose,hp.symm] at hh
  rw [family_output,hh]


end Localize

end Residual

end Subthree.Frob
