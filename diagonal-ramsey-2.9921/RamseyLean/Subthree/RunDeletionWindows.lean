import Subthree.RunDeletionPrices

/-! Assemble all the marked tests from convergence of the three sums and the uniform estimates after deleting columns. -/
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

variable {Λ : X → Measure Y} {w : Ramsey.Model.Lists Ω Y} {W : ℕ → Set Y}
  {l : ℕ} {F : ℝ}


def WindowLimits (R : Run P) (G : Bool → R.Scores) (C : Ramsey.Codes X)
    (d : Approximation.Window ρ p a Λ w W j r.val k l) :=
  ∀ (n : ℕ) (A : Set X), A ∈ C.sets → ∀ B ∈ d.H.sets, ∃ b c : ℝ,
    ENNReal.ofReal b =
      (∫⁻ u in A, (a.ordered j r.val k).seen a.colour d.κ n B u ∂ρ) ∧
    ENNReal.ofReal c = (∫⁻ u in A, (d.κ u) (Prod.snd ⁻¹' B) ∂ρ) ∧
    R.DeletedLimit G j r.val (n + 1) b c

theorem WindowLimits.stages {d : Approximation.Window ρ p a Λ w W j r.val k l}
    (h : R.WindowLimits (r := r) G C d)
    (hp : R.Deletions) (hc : R.ModelPrices a) :
    d.stages (R.graph G) C := by
  intro n A hA B hB
  obtain ⟨b,c,hb,hh,hl⟩ := h n A hA B hB
  exact ⟨b,c,hb,hh,hp.approx (r := r) hc hl (le_add_of_nonneg_left (by positivity))⟩

structure MarkedLimits (R : Run P) (G : Bool → R.Scores) (C : Ramsey.Codes X)
    (ρ : Measure X) (p : X → Measure Ω) (a : Ramsey.Model Ω Y) (Λ : X → Measure Y)
    (w : Ramsey.Model.Lists Ω Y) (W : ℕ → Set Y) where
  win : ∀ (j : Bool) (r : Ramsey.Ratio) k l, Approximation.Window ρ p a Λ w W j r.val k l
  tests : ∀ j r k l, R.WindowLimits (r := r) G C (win j r k l)
  growth : ∀ k l n, l ≤ n → ∀ ω, ∃ L, (w k n ω).Perm (w k l ω ++ L)
  tallies : ∀ k l, ∀ h : Fin k → Y → ℝ, (∀ i, Measurable (h i)) →
    Measurable (Ramsey.Tally (w k l) (Ramsey.productTest h))

def MarkedLimits.marked (d : R.MarkedLimits G C ρ p a Λ w W)
    (hp : R.Deletions) (hc : R.ModelPrices a) :
    Marked (R.graph G) C ρ p a Λ w W :=
  ⟨d.win,fun j r k l => (d.tests j r k l).stages hp hc,d.growth,d.tallies⟩

end Subthree.Run
