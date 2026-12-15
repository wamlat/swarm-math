import Subthree.ThirdBounds

/-! Small dimensional losses in each space preserve at least half the original lower bound. -/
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

variable [DecidableEq I] [DecidableEq J]

def tolerance (D ξ : ℝ) := ξ / (6*D^2)

lemma tolerance_pos (hd : 0 < D) (hξ : 0 < ξ) : 0 < tolerance D ξ := by
  unfold tolerance
  positivity

lemma retain_third (hx : Bounds μ x n D) (hy : Bounds μ y n D)
    (hξ : 0 < ξ) (hs : ξ < mixedThird μ x y)
    (hp : IsProj P) (hq : IsProj Q)
    (hl : (1-P).trace ≤ tolerance D ξ ^ 2 * n^2)
    (hk : (1-Q).trace ≤ tolerance D ξ ^ 2 * n^2) :
    ξ/2 < mixedThird μ (projectRows P x) (projectRows Q y) := by
  have hd := hx.pos
  have he := tolerance_pos hd hξ
  have hh := mixed_loss (mul_nonneg hd.le he.le) hd.le hp hq hx.fourth hy.fourth
    (hx.discard hp.compl hl) (hy.discard hq.compl hk)
  have hu : 3*(D*tolerance D ξ)*D = ξ/2 := by
    unfold tolerance
    field_simp
    ring
  rw [hu] at hh
  linarith only [hs,hh]

end Localize

end Residual

end Subthree.Frob
