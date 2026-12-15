import Subthree.LargeSection

/-! Localize after arbitrary prescribed losses given a uniform large-section estimate. -/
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

def Sections (μ : Weights W) (x : W → Vec I) (y : W → Vec J)
    (n D ξ M η : ℝ) :=
  ∀ (F : Matrix I I ℝ) (G : Matrix J J ℝ), IsProj F → IsProj G →
    Prepared μ (projectRows F x) (projectRows G y) n D (ξ/2) (cutLevel D (tolerance D ξ)) →
    Alternative μ (projectRows F x) (projectRows G y) n M η

variable [DecidableEq I] [DecidableEq J]

theorem local_witness (hx : Bounds μ x n D) (hy : Bounds μ y n D)
    (hξ : 0 < ξ) (hs : ξ < mixedThird μ x y)
    (hm : 0 < M) (hη : 0 < η) (ha : Sections μ x y n D ξ M η)
    (hc : Schedule D (cutLevel D (tolerance D ξ)) M (D^2) η C ε)
    (hp : IsProj P) (hq : IsProj Q)
    (hl : (1-P).trace ≤ tolerance D ξ ^ 2 * n^2 / 2)
    (hk : (1-Q).trace ≤ tolerance D ξ ^ 2 * n^2 / 2) :
    Witness μ x y x P Q n C ε := by
  obtain ⟨F,G,hf,hF,hg,hG,h⟩ := simultaneous_cuts hx hy hξ hs hp hq hl hk
  exact (witness_of_large hf hg h (ha F G hf hg h) hc hm hη hx.fourth hy.fourth).nested hF hG


end Localize

end Residual

end Subthree.Frob
