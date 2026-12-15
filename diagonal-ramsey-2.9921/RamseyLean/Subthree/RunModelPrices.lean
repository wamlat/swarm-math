import Subthree.RunBatchLimits

/-! Calibrate the graph prices directly to the universal regular cost used by the numerical tables. -/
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

open MeasureTheory
open scoped ENNReal
variable {X Ω Y : Type} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
  {C : Ramsey.Codes X} {ρ : Measure X} {p : X → Measure Ω}
  {a : Ramsey.Model Ω Y} {r : Ramsey.Ratio}


structure ModelPrices (R : Run P) (a : Ramsey.Model Ω Y) : Prop where
  D : a.D = R.edgePrice
  μ : a.μ = weightPrice s
  K : ∀ j, a.K j = Regular.cost (R.limitingDen j)
  J : ∀ j, a.J j = Subthree.J (R.limitingDen j)
  both : a.combined = R.jointPrice

def Tilts (R : Run P) (G : Bool → R.Scores) :=
  ∀ (j : Bool) (t : Ramsey.Ratio), R.Tilt G j t.val (Regular.cost (R.limitingDen j) t.val)

theorem ModelPrices.joint (h : R.ModelPrices a) (G : Bool → R.Scores) (hm : 1 ≤ M) :
    R.PlainAt G .both M (a.cost .both) U := by
  rw [Ramsey.Model.cost,h.both]
  exact both_plain G hm

theorem ModelPrices.single (h : R.ModelPrices a) (ht : R.Tilts G) (j : Bool)
    (r : Ramsey.Ratio) (hm : 1 ≤ M) :
    R.PlainAt G (.single j r.val) M (a.cost (.single j r.val)) U := by
  rw [Ramsey.Model.cost,h.μ,h.K]
  exact (ht j r).single hm

theorem ModelPrices.mixed (h : R.ModelPrices a) (ht : R.Tilts G) (j : Bool)
    (r : Ramsey.Ratio) (hm : 1 ≤ M) :
    R.PlainAt G (.mixed j r.val) M (a.cost (.mixed j r.val)) U := by
  rw [Ramsey.Model.cost,h.μ,h.K,h.D]
  exact Tilt.mixed j (ht (!j) r) hm

end Subthree.Run
