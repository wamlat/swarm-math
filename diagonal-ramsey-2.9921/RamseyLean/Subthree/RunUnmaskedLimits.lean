import Subthree.RunModelPrices

/-! Convergence plus the regular factors supplies all unmasked tests, with no limiting price inequality assumed. -/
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


def UnmaskedLimits (R : Run P) (G : Bool → R.Scores) (C : Ramsey.Codes X)
    (ρ : Measure X) (p : X → Measure Ω) (a : Ramsey.Model Ω Y) :=
  R.BatchLimits G C ρ p a .both ∧ ∀ (j : Bool) (r : Ramsey.Ratio),
    R.BatchLimits G C ρ p a (.mixed j r.val) ∧ R.BatchLimits G C ρ p a (.single j r.val)

theorem UnmaskedLimits.unmarked (h : R.UnmaskedLimits G C ρ p a)
    (hc : R.ModelPrices a) (ht : R.Tilts G) :
    Unmarked (R.graph G) C ρ p a :=
  ⟨h.1.plain rfl (fun _ hm => hc.joint G hm),
    fun j r => ⟨(h.2 j r).1.plain rfl (fun _ hm => hc.mixed ht j r hm),
      (h.2 j r).2.plain rfl (fun _ hm => hc.single ht j r hm)⟩⟩

theorem UnmaskedLimits.inputs (h : R.UnmaskedLimits G C ρ p a)
    (hc : R.ModelPrices a) (ht : R.Tilts G)
    {Λ : X → Measure Y} {w : Ramsey.Model.Lists Ω Y} {W : ℕ → Set Y}
    (d : Marked (R.graph G) C ρ p a Λ w W) (hm : Measurable p)
    (hp : ∀ᵐ u ∂ρ, IsProbabilityMeasure (p u)) (F : ∀ i, Ramsey.Factors (R.graph G i))
    (hg : Tendsto (fun i => (F i).pair) U (𝓝 b)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i => (F (φ i)).pair) atTop (𝓝 b) ∧
      Ramsey.Inputs (R.graph G ∘ φ) C ρ p a Λ w W :=
  d.pairing (h.unmarked hc ht) hm hp F hg

end Subthree.Run
