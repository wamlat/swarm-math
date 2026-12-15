import Subthree.ApproximationInputs

/-! The weak convergence input for unmasked scores involves only ordinary hit and mass sums on type events. -/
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


def BatchLimits (R : Run P) (G : Bool → R.Scores) (C : Ramsey.Codes X)
    (ρ : Measure X) (p : X → Measure Ω) (a : Ramsey.Model Ω Y) (m : Ramsey.Mode) :=
  ∀ (n : ℕ) (A : Set X), A ∈ C.sets → ∃ (b c : ℝ) (k : ℕ) (B : ∀ i, Ramsey.Batch (R.graph G i)),
    ENNReal.ofReal b = (∫⁻ u in A, ∫⁻ ω, unmarked a m n ω ∂p u ∂ρ) ∧
    ENNReal.ofReal c = ρ A ∧
    (∀ᶠ i in U, (B i).size ≤ k ∧ ∀ j, ((B i).box j).score =
      (R.graph G i).value m (fun _ => univ)) ∧
    Tendsto (fun i => (B i).total (fun q => q.hit m.which (n+1))) U (𝓝 b) ∧
    Tendsto (fun i => (B i).total Ramsey.Box.mass) U (𝓝 c)

theorem BatchLimits.plain (h : R.BatchLimits G C ρ p a m) (ho : m.ordered = false)
    (ht : ∀ M, 1 ≤ M → R.PlainAt G m M (a.cost m) U) :
    PlainMoments (R.graph G) C ρ p a m U := by
  intro n A hA
  obtain ⟨b,c,k,B,hb,hc,hs,hi,hj⟩ := h n A hA
  exact ⟨b,c,hb,hc,(ht ((n:ℝ)+1) (le_add_of_nonneg_left (by positivity))).batch ho B hs hi hj⟩

end Subthree.Run
