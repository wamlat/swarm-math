import Subthree.TestPayoff

/-! A single bound covers the finitely many moment, trace, and replacement constants at fixed graph parameters. -/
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

variable {d' b' a' C' : ℝ}
open Weighted (momentBound)

def productSize (a C : ℝ) := √(momentBound a C 4 + momentBound a C 8)

def linearPrice (b a C : ℝ) :=
  √((b^2 * productSize a C)^2 + (momentBound a C 4 + momentBound a C 16)) *
    √(momentBound a C 2) + b^2 * productSize a C ^ 2

structure Budget (u η c d b a C d' b' a' C' B : ℝ) : Prop where
  unit : 1 ≤ B
  point : d+momentBound a C 4 ≤ B
  size : d' ≤ B
  first : b*d' ≤ B
  second : b*√(momentBound a C 4)*√(momentBound a' C' 4) ≤ B
  energy : b'*momentBound a C 4 ≤ B
  square : 1+√(momentBound a C 8)*√(momentBound a' C' 8) ≤ B
  secondTrace : b*productSize a C*√(√(momentBound a' C' 8)*√(momentBound a C 4)) ≤ B
  energyTrace : b*productSize a C*√(√(momentBound a C 8)*√(momentBound a' C' 4)) ≤ B
  linear : √(Weighted.cost u η c)*linearPrice b a C ≤ B
  replacement : replacementCost u η c a C * (2/c) ≤ B

lemma choose_budget (u η c d b a C d' b' a' C' : ℝ) :
    ∃ B, Budget u η c d b a C d' b' a' C' B := by
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop (1),
    eventually_ge_atTop (d+momentBound a C 4),
    eventually_ge_atTop (d'),
    eventually_ge_atTop (b*d'),
    eventually_ge_atTop (b*√(momentBound a C 4)*√(momentBound a' C' 4)),
    eventually_ge_atTop (b'*momentBound a C 4),
    eventually_ge_atTop (1+√(momentBound a C 8)*√(momentBound a' C' 8)),
    eventually_ge_atTop (b*productSize a C*√(√(momentBound a' C' 8)*√(momentBound a C 4))),
    eventually_ge_atTop (b*productSize a C*√(√(momentBound a C 8)*√(momentBound a' C' 4))),
    eventually_ge_atTop (√(Weighted.cost u η c)*linearPrice b a C),
    eventually_ge_atTop (replacementCost u η c a C * (2/c))] with B h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩


end Band

end Residual

end Subthree.Frob
