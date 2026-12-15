import Subthree.BandDisplacement

/-! Common finite estimates for an arbitrary spectral test. The bounds below will be supplied at the graph scale. -/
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
variable {δ B M : ℝ}

structure Estimates (n t δ : ℝ) (F : Matrix I I ℝ) (ν : Weights V)
    (v : V → Vec I) (B : ℝ) : Prop where
  power : 1 ≤ n
  level : 1 ≤ t
  unit : 1 ≤ B
  positive : 0 ≤ δ
  cut : D.Cut n t F
  points : μ.mean (fun i => ‖D.point n i‖^2) ≤ B*n
  size : ∀ j, ‖v j‖^2 ≤ B*n
  first : μ.mean (fun i => ν.mean fun j => D.p n F i (v j)) ≤ t⁻¹*B
  second : μ.mean (fun i => ν.mean fun j => D.p₂ n F i (v j)) ≤ t⁻¹*B
  energy : μ.mean (fun i => ν.mean fun j => D.energy n F i (v j)) ≤ δ*(B*n)
  square : μ.mean (fun i => ν.mean fun j => D.p n F i (v j)^2) ≤ B
  secondTrace : nuclear (encode μ ν (fun i j => D.p₂ n F i (v j))) ≤ B*n
  energyTrace : nuclear (encode μ ν (fun i j => D.energy n F i (v j))) ≤ B*n


end Band

end Residual

end Subthree.Frob
