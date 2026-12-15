import Subthree.RunReferenceReduction

/-! The regular price follows from bounded comparison and the three reference estimates on each mixed hierarchy. -/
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

def ReferenceLikelihoods (R : Run P) (E Z : Projector R.Row) (j : Bool) (t b : ℝ) :=
  ∃ C : ℕ → ℝ, ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ M : Level R.Row, ∀ G : R.MixedHierarchy E Z j ε M, G.ReferenceTrials t b C m ε

lemma ReferenceLikelihoods.bounded (h : R.ReferenceLikelihoods E Z j t b)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ M : Level R.Row, ∀ G : R.MixedHierarchy E Z j ε M,
      G.Comparison) :
    R.BoundedLikelihoods E Z j t b := by
  obtain ⟨C,hC⟩ := h
  exact ⟨fun p => C p + 2,fun m ε he M G =>
    G.bounded_of_reference (hc ε he M G) (hC m ε he M G) he⟩

theorem ThreePieces.tilts_of_reference (h : R.ThreePieces E F Z)
    (hc : ∀ j ε, 0 < ε → ∀ M : Level R.Row, ∀ G : R.MixedHierarchy E Z j ε M, G.Comparison)
    (hr : ∀ j (r : Ramsey.Ratio),
      R.ReferenceLikelihoods E Z j r.val (Regular.cost (R.limitingDen j) r.val)) :
    R.Tilts (R.regularScore E) :=
  h.tilts_of_bounded fun j r => (hr j r).bounded (hc j)

end Subthree.Run
