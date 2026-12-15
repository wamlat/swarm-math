import Subthree.PairedFamilies

/-! The direct sum of the projected tensor squares is itself an orthogonal projection. -/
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

lemma orthogonal_sum {A : K → Matrix I I ℝ} (hp : ∀ j, IsProj (A j))
    (ho : ∀ i j, i ≠ j → A i*A j = 0) : IsProj (∑ j, A j) := by
  constructor
  · simp only [Matrix.transpose_sum,fun i => (hp i).symm]
  rw [Matrix.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Matrix.mul_sum,sum_eq_single j]
  · exact (hp j).square
  · exact fun i _ hi => ho j i (Ne.symm hi)
  · simp

open Quad (kron kron_transpose)

lemma Ranges.sum_projection (h : Ranges μ x F L₁ n C) : IsProj (∑ i, L₁ i) :=
  orthogonal_sum (fun i => (h.small i).proj) h.disjoint

lemma Ranges.lift_projection (h : Ranges μ x F L₁ n C) : IsProj (liftFamily L₁) := by
  apply orthogonal_sum
  · intro i
    have hp := (h.small i).proj
    constructor
    · rw [kron_transpose,hp.symm]
    · erw [← Matrix.mul_kronecker_mul,hp.square]
      rfl
  intro i j hij
  erw [← Matrix.mul_kronecker_mul,h.disjoint i j hij,Matrix.zero_kronecker]


end Localize

end Residual

end Subthree.Frob
