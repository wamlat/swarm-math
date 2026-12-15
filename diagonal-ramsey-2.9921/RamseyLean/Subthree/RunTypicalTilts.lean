import Subthree.RunTypicalTrials

/-! Reduction of the regular price to pointwise estimates in probability for Gaussian references. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

variable {D H : Level R.Row}
variable {k l : ℕ} {α : ℝ} {M : Level R.Row} (G : R.MixedHierarchy E Z j α M)
variable {A : Type} [Fintype A] {p q : ℕ}
open Retain.Chaos
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)
open MeasureTheory Regular
variable {f : ScalarTest}
open Regular.Frame
open Ent.Normal (pair_inner pair_norm)
variable {g : ScalarTest} {r c : ℝ} {x z : ℝ → (ℕ → ℝ) → ℝ}
variable {K D₀ : ℝ} {F₁ F₂ : Sample → ℝ}
open scoped Classical
variable {A₁ A₂ : Set Sample}
variable {φ : ℝ → ℝ} {n : ℕ} {N : ℝ}

def TypicalLikelihoods (R : Run P) (E Z : Projector R.Row) (j : Bool) (t b : ℝ) :=
  ∃ C : ℕ → ℝ, ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ M : Level R.Row, ∀ G : R.MixedHierarchy E Z j ε M, G.TypicalTrials t b C m ε

theorem TypicalLikelihoods.reference (ht : R.TypicalLikelihoods E Z j t b) :
    R.ReferenceLikelihoods E Z j t b := by
  obtain ⟨C,hC⟩ := ht
  exact ⟨C,fun m ε he M G => G.reference_of_typical he (hC m ε he M G)⟩

theorem ThreePieces.tilts_of_typical (h : R.ThreePieces E F Z)
    (hr : ∀ j (r : Ramsey.Ratio),
      R.TypicalLikelihoods E Z j r.val (Regular.cost (R.limitingDen j) r.val)) :
    R.Tilts (R.regularScore E) :=
  h.tilts_of_gaussian fun j r => (hr j r).reference

end Subthree.Run
