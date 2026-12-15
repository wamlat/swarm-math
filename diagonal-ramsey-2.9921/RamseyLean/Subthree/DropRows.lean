import Subthree.KernelWeight

/-! Deleting long rows only removes kernel entries and leaves all other entries unchanged. -/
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

def Drop (x w : W → Vec I) (B : ℝ) := ∀ i, w i = x i ∨ w i = 0 ∧ B ≤ ‖x i‖

def clipped (x : W → Vec I) (L₁ : Fin m → Matrix I I ℝ) (B : ℝ) (j : Fin m) :=
  Flat.truncate x (L₁ j) B

omit [Fintype W] in
lemma clipped_drop (x : W → Vec I) (L₁ : Fin m → Matrix I I ℝ) (B : ℝ) (j : Fin m) :
    Drop (blocks x L₁ j) (clipped x L₁ B j) B := by
  intro i
  unfold clipped Flat.truncate blocks projectRows
  split
  · exact Or.inl rfl
  · next he => exact Or.inr ⟨rfl,le_of_not_ge he⟩

omit [Fintype W] in
lemma Drop.kernel_cases (h : Drop x w B) (i k : W) :
    kernel w i k = kernel x i k ∨
      kernel w i k = 0 ∧ (B ≤ ‖x i‖ ∨ B ≤ ‖x k‖) := by
  unfold kernel
  rcases h i with hi|⟨hi,hb⟩
  · rcases h k with hk|⟨hk,hb⟩
    · exact Or.inl (by rw [hi,hk])
    exact Or.inr ⟨by rw [hk,inner_zero_right],Or.inr hb⟩
  exact Or.inr ⟨by rw [hi,inner_zero_left],Or.inl hb⟩

omit [Fintype W] in
lemma Drop.kernel_sq (h : Drop x w B) (i k : W) :
    kernel w i k ^ 2 ≤ kernel x i k ^ 2 := by
  rcases h.kernel_cases i k with he|⟨he,_⟩
  · rw [he]
  rw [he,zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact sq_nonneg _


end Localize

end Residual

end Subthree.Frob
