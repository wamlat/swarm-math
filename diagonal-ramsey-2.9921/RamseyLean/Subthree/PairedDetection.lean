import Subthree.ClippedArray

/-! Apply the paired-range and truncation estimates at the scale required by regression. -/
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

theorem Pairs.detection (h : Pairs μ x y F G L₁ L₂ n C ε)
    (hx : Bounds μ x n D) (hy : Bounds μ y n D)
    (hr : 0 < r) (he : 0 < ε) (hl : r/2*n ≤ m) (hm : (m:ℝ) ≤ r*n) :
    Detection μ x (clipped x L₁ (height r C D ε ^ 2)) (clipped y L₂ (height r C D ε ^ 2))
      n r D (height r C D ε ^ 2) (r/4*ε) :=
  ⟨hx,hm,h.first.controlled hx (sq_nonneg _),h.last.controlled hy (sq_nonneg _),
    h.clipped_gain hx hy hr he hl hm⟩

theorem detection_of_sections [DecidableEq I] [DecidableEq J]
    (hx : Bounds μ x n D) (hy : Bounds μ y n D)
    (hξ : 0 < ξ) (hs : ξ < mixedThird μ x y)
    (hm : 0 < M) (hη : 0 < η) (ha : Sections μ x y n D ξ M η)
    (hc : 0 < C) (he : 0 < ε)
    (hp : Schedule D (cutLevel D (tolerance D ξ)) M (D^2) η C ε)
    (hf : Flat.Good μ x n a u F) (hu : u ≤ reserve D ξ/2)
    (hr : r = fraction (reserve D ξ) C) (hl : 2 ≤ r*n) :
    ∃ (L₁ : Fin ⌊r*n⌋₊ → Matrix I I ℝ) (e : Fin ⌊r*n⌋₊ → W → Vec J),
      Ranges μ x F L₁ n C ∧
      Detection μ x (clipped x L₁ (height r C D ε ^ 2)) e n r D (height r C D ε ^ 2) (r/4*ε) := by
  subst r
  obtain ⟨L₁,L₂,h⟩ := paired_families hx hy hξ hs hm hη ha hc hp hf hu
  have ht := fraction_pos (reserve_pos hx.pos hξ) hc
  exact ⟨_,_,h.first,h.detection hx hy ht he (floor_length hl)
    (Nat.floor_le (mul_pos ht hx.power).le)⟩


end Localize

end Residual

end Subthree.Frob
