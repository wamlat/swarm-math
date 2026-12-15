import Subthree.BulkProjection

/-! Section 36. Lower bound for the centered square from a low-energy projection and the integrated exceptional estimate. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

variable {p δ n : ℝ} {γ : Weights V}

variable {e ξ : ℝ} {X Y E : W → V → ℝ} {d : V → ℝ}

def total (p δ c h a C K e : ℝ) :=
  Bulk.penalty p δ c h a C K e + (2/c)*(5*K*e^2)

theorem quadratic (hp : Weighted.Input μ ν L n r p δ c) (hs : Ent.Density σ μ h)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (ha : 0 < a) (hw : a ≤ σ.mean f)
    (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) (he : e ∈ Set.Ioc (0:ℝ) 1) (hk : 0 ≤ K)
    (hu : Approx σ ν u q X n e C K) (hx : Exceptions σ ν g X n e K) :
    -total p δ c h a C K e ≤ score σ ν L f g X := by
  unfold total
  linarith only [signal_lower hp hs hf ha hw hg hu.row hu.col he hu.mean,
    hu.gap hx he hk hf hg hp]


end Bulk

end Subthree
