import Subthree.ThirdComparison

/-! Separate the losses at the three slots of the mixed tensor. -/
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

lemma mixed_split (hp : IsProj P) (hq : IsProj Q) (μ : Weights W)
    (x : W → Vec I) (y : W → Vec J) :
    mixedThird μ x y =
      mixedThird μ (projectRows P x) (projectRows Q y) +
      triple μ (projectRows (1-P) x) x y +
      triple μ (projectRows (1-P) x) (projectRows P x) y +
      triple μ (projectRows (1-Q) y) (projectRows P x) (projectRows P x) := by
  unfold mixedThird triple
  rw [← Weights.avg_add,← Weights.avg_add,← Weights.avg_add]
  congr 1
  funext i j
  rw [kernel_split hp x i j,kernel_split hq y i j]
  ring

theorem mixed_loss {r : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ D)
    (hp : IsProj P) (hq : IsProj Q) (hx : gramMoment μ x 4 ≤ D^2) (hy : gramMoment μ y 4 ≤ D^2)
    (hl : gramMoment μ (projectRows (1-P) x) 2 ≤ r^2)
    (hk : gramMoment μ (projectRows (1-Q) y) 2 ≤ r^2) :
    mixedThird μ x y ≤ mixedThird μ (projectRows P x) (projectRows Q y) + 3*r*D := by
  have hu : gramMoment μ (projectRows P x) 4 ≤ D^2 :=
    (compressed_moments hp.bound μ x 4).trans hx
  rw [mixed_split hp hq]
  linarith only [triple_bound hl hx hy hr hd,triple_bound hl hu hy hr hd,
    triple_bound hk hu hu hr hd]

end Localize

end Residual

end Subthree.Frob
