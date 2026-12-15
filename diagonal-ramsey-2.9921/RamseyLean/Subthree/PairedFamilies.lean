import Subthree.PackLength

/-! Obtain orthogonal families inside the initial flat subspace from uniform large sections. -/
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

variable [DecidableEq I] [DecidableEq J]

def reserve (D ξ : ℝ) := tolerance D ξ ^ 2 / 2

lemma reserve_pos (hd : 0 < D) (hξ : 0 < ξ) : 0 < reserve D ξ :=
  div_pos (sq_pos_of_pos (tolerance_pos hd hξ)) (by norm_num)

theorem Sections.available (ha : Sections μ x y n D ξ M η)
    (hx : Bounds μ x n D) (hy : Bounds μ y n D)
    (hξ : 0 < ξ) (hs : ξ < mixedThird μ x y)
    (hm : 0 < M) (hη : 0 < η)
    (hc : Schedule D (cutLevel D (tolerance D ξ)) M (D^2) η C ε) :
    Available μ x y n C ε (reserve D ξ) := by
  intro P Q hp hq hl hr
  rw [reserve,div_mul_eq_mul_div] at hl hr
  exact local_witness hx hy hξ hs hm hη ha hc hp hq hl hr

theorem paired_families (hx : Bounds μ x n D) (hy : Bounds μ y n D)
    (hξ : 0 < ξ) (hs : ξ < mixedThird μ x y)
    (hm : 0 < M) (hη : 0 < η) (ha : Sections μ x y n D ξ M η)
    (hc : 0 < C) (hp : Schedule D (cutLevel D (tolerance D ξ)) M (D^2) η C ε)
    (hf : Flat.Good μ x n r u F) (hu : u ≤ reserve D ξ/2) :
    ∃ (L₁ : Fin ⌊fraction (reserve D ξ) C*n⌋₊ → Matrix I I ℝ)
      (L₂ : Fin ⌊fraction (reserve D ξ) C*n⌋₊ → Matrix J J ℝ),
      Pairs μ x y F 1 L₁ L₂ n C ε := by
  exact (ha.available hx hy hξ hs hm hη hp).many hx.power hc
    (reserve_pos hx.pos hξ) hf.projection
    (hf.loss.trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _)))


end Localize

end Residual

end Subthree.Frob
