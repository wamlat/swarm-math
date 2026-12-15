import Subthree.ShearEnergy

/-! A corrected Gaussian test on the selected spectral band. No limiting argument is needed here. -/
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

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

def weightCost (n τ ε : ℝ) (F : Matrix I I ℝ) (v : V → Vec I) (H : W → V → ℝ)
    (ν : Weights V) (w : W → V → ℝ) :=
  μ.mean (fun i => ν.mean fun j => Ent.xlog (w i j)) +
  ν.mean (fun j => ‖D.shearBlock n τ F (v j)‖^2) +
  4*ε*μ.mean (fun i => ‖D.point n i‖^2) +
  2*ε*μ.mean (fun i => ν.mean fun j => w i j * D.displacement n τ F i (v j)) +
  4*ε*nuclear (encode μ ν (D.correction n τ F v H))

theorem entropy_test (hp : Ent.ProductBound μ ν T b) (hb : 0 ≤ b) (he : 0 ≤ ε)
    {l : W → ℝ} {k : V → ℝ} (hl : ∀ i, 0 ≤ l i) (hk : ∀ j, 0 ≤ k j)
    {w : W → V → ℝ} (hw : MarginalCap μ ν w)
    (hh : ∀ i j, w i j = weightAt ε (l i) (k j) (D.exponentTest n τ F v H i j)) :
    μ.mean (fun i => ν.mean fun j => T i j * w i j) ≤
      b * (1 + D.weightCost n τ ε F v H ν w) := by
  apply shear_test hp hb he hl hk (D.point n) (fun j => D.shearBlock n τ F (v j))
    (D.correction n τ F v H) hw
  intro i j
  rw [D.corrected_form,hh]


end Band

end Residual

end Subthree.Frob
