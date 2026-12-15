import Subthree.OrthogonalSum

/-! Control the squared sum of squared block kernels by a fourth Gram moment. -/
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

variable {m : ℕ} {L₁ : Fin m → Matrix I I ℝ} {L₂ : Fin m → Matrix J J ℝ}

variable {v v' : Fin m → W → Vec I} {e e' : Fin m → W → Vec J}

def blocks (x : W → Vec I) (L₁ : Fin m → Matrix I I ℝ) (j : Fin m) :=
  projectRows (L₁ j) x

def squares (v : Fin m → W → Vec I) (i k : W) := ∑ j, kernel (v j) i k ^ 2

omit [Fintype W] in
lemma kernel_proj (hp : IsProj P) (x : W → Vec I) (i k : W) :
    kernel (projectRows P x) i k = ⟪x i,P*x k⟫ := by
  rw [kernel,projectRows,projectRows,move_left,← Matrix.mul_assoc,hp.gram]

lemma Ranges.squares_eq (h : Ranges μ x F L₁ n C) (i k : W) :
    squares (blocks x L₁) i k = kernel (projectRows (liftFamily L₁) (liftTwo x)) i k := by
  rw [kernel_proj h.lift_projection,liftFamily,Matrix.sum_mul,inner_sum]
  apply sum_congr rfl
  intro j _
  rw [← kernel_proj (show IsProj (Quad.kron (L₁ j) (L₁ j)) by
    have hp := (h.small j).proj
    constructor
    · rw [Quad.kron_transpose,hp.symm]
    · erw [← Matrix.mul_kronecker_mul,hp.square]; rfl)]
  change _ = kernel (projectRows _ (productRows x x)) _ _
  rw [← prod_map,product_kernel,sq]
  rfl

lemma Ranges.squares_mean (h : Ranges μ x F L₁ n C) :
    μ.avg (fun i k => squares (blocks x L₁) i k ^ 2) ≤ gramMoment μ x 4 := by
  simp only [h.squares_eq]
  exact (compressed_moments h.lift_projection.bound μ (liftTwo x) 2).trans_eq (dyad_moment μ x 2)


end Localize

end Residual

end Subthree.Frob
