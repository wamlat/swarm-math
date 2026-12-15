import Subthree.ClippedGain

/-! Collect length, variance and fourth moment bounds for each truncated array. -/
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

variable {y' : W → Vec J}

structure Controlled (μ : Weights W) (v : Fin m → W → Vec I) (n D B : ℝ) : Prop where
  size : ∀ j i, ‖v j i‖ ≤ B
  variance : ∀ j, Variance μ (v j) (D/n)
  overlap : μ.avg (fun i k => squares v i k ^ 2) ≤ D^2

lemma Ranges.controlled (h : Ranges μ x F L₁ n C) (hx : Bounds μ x n D)
    (hb : 0 ≤ B) : Controlled μ (clipped x L₁ B) n D B := by
  refine ⟨?_,?_,(h.clipped_squares B).trans hx.fourth⟩
  · intro j i
    unfold clipped Flat.truncate
    split
    · assumption
    · rwa [norm_zero]
  intro j u
  apply le_trans _ ((hx.image (h.small j).proj.bound).variance u)
  apply μ.mean_mono
  intro i
  unfold clipped Flat.truncate projectRows
  split
  · exact le_rfl
  · rw [inner_zero_left,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _

structure Detection (μ : Weights W) (x : W → Vec I) (v : Fin m → W → Vec I)
    (e : Fin m → W → Vec J) (n r D B ε : ℝ) : Prop where
  prior : Bounds μ x n D
  count : (m:ℝ) ≤ r*n
  first : Controlled μ v n D B
  last : Controlled μ e n D B
  test : ε < jointTest μ x v e


end Localize

end Residual

end Subthree.Frob
