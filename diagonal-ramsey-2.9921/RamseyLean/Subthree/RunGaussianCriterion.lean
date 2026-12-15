import Subthree.RunBoundedTransfer

/-! Reduction of the regular graph tilts to the Gaussian reference estimates alone. -/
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

theorem ThreePieces.tilts_of_gaussian (h : R.ThreePieces E F Z)
    (hr : ∀ j (r : Ramsey.Ratio),
      R.ReferenceLikelihoods E Z j r.val (Regular.cost (R.limitingDen j) r.val)) :
    R.Tilts (R.regularScore E) :=
  h.tilts_of_reference (fun _ _ _ _ G => G.compare) hr

end Subthree.Run
