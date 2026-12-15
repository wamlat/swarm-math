import Subthree.RunUnmaskedLimits
import Subthree.RecordBridge

/-! Data still to be built from a graph run. No price inequalities on the limiting edge law are fields of this structure. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {K : R.Scores}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}
open Averaging
variable {H : ∀ k i, R.Tuple k i → Prop}

variable {q : Option Bool} {m : Ramsey.Mode} {G : Bool → R.Scores}

open Approximation
variable {L : Filter ℕ}

open MeasureTheory Compare
open scoped ENNReal


structure LimitData (R : Run P) (G : Bool → R.Scores) where
  X : Type
  Ω : Type
  Y : Type
  [xs : MeasurableSpace X]
  [os : MeasurableSpace Ω]
  [ys : MeasurableSpace Y]
  C : Ramsey.Codes X
  ρ : Measure X
  prob : IsProbabilityMeasure ρ
  p : X → Measure Ω
  measurable : Measurable p
  probability : ∀ᵐ u ∂ρ, IsProbabilityMeasure (p u)
  Λ : X → Measure Y
  sig : ∀ u, SigmaFinite (Λ u)
  a : Ramsey.Model Ω Y
  w : Ramsey.Model.Lists Ω Y
  W : ℕ → Set Y
  prices : R.ModelPrices a
  off : s.u = 0 → ∀ i, a.jump false i = 0
  plain : R.UnmaskedLimits G C ρ p a
  marked : Marked (R.graph G) C ρ p a Λ w W
  z : X → ℝ
  gram : ∀ i, Ramsey.Factors (R.graph G i)
  integrable : Integrable z ρ
  covariance : Tendsto (fun i => (gram i).pair) U (𝓝 (∫ u, z u ∂ρ))
  spectra : ∀ᵐ u ∂ρ, Nonempty (Marginal.Laws a (p u))
  association : ∀ᵐ u ∂ρ, 0 ≤ z u → Associated ((p u).map (Compare.pair a))
  noise : ∀ᵐ u ∂ρ, ∃ B : ℕ → Poisson.Window Ω Y,
    (∀ n, (B n).intensity = (Λ u).restrict (W n)) ∧
    (∀ n k ω, (w k n ω).Perm (((B n).points ω).tuples k)) ∧
    (∀ n, Poisson.Local (B n) a) ∧ (∀ n, Poisson.Free (B n) (p u) a) ∧
    Poisson.Exhausts B a (p u)

attribute [instance] LimitData.xs LimitData.os LimitData.ys

end Subthree.Run
