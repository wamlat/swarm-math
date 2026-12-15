import Subthree.BandTails

/-! Apply the two marginal factors to the corrected exponential and retain its entropy inequality. -/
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

variable {γ q K₁ : ℝ}

def test (n τ ε : ℝ) (F : Matrix I I ℝ) (v : V → Vec I) (H : W → V → ℝ)
    (ν : Weights V) := normalized μ ν ε (D.exponentTest n τ F v H)

lemma test_cap (n τ ε : ℝ) (F : Matrix I I ℝ) (v : V → Vec I) (H : W → V → ℝ)
    (ν : Weights V) : MarginalCap μ ν (D.test n τ ε F v H ν) :=
  norm_cap _ _ _ _

theorem test_entropy (hp : Ent.ProductBound μ ν T b) (hb : 0 ≤ b) (he : 0 ≤ ε)
    (n τ : ℝ) (F : Matrix I I ℝ) (v : V → Vec I) (H : W → V → ℝ) :
    let w := D.test n τ ε F v H ν
    μ.mean (fun i => ν.mean fun j => T i j * w i j) ≤
      b * (1 + D.weightCost n τ ε F v H ν w) := by
  let W₀ := fun i j => exp (ε * D.exponentTest n τ F v H i j)
  exact D.entropy_test hp hb he
    (fun i => (trim_pos (ν.mean (W₀ i))).le)
    (fun j => (trim_pos (μ.mean (fun i => W₀ i j))).le)
    (D.test_cap n τ ε F v H ν) (fun _ _ => rfl)

def smallTerms (n τ : ℝ) (F : Matrix I I ℝ) (v : V → Vec I) (ν : Weights V) :=
  τ^2*μ.mean (fun i => ν.mean fun j => D.p n F i (v j)) +
    μ.mean (fun i => ν.mean fun j => D.p₂ n F i (v j))


end Band

end Residual

end Subthree.Frob
