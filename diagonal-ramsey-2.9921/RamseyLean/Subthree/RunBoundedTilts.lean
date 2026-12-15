import Subthree.RunBoundedReduction

/-! Reduction from regular graph tilts to bounded continuous tests on the scalar likelihood polynomials. -/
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

def BoundedLikelihoods (R : Run P) (E Z : Projector R.Row) (j : Bool) (t b : ℝ) :=
  ∃ C : ℕ → ℝ, ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ M : Level R.Row, ∀ G : R.MixedHierarchy E Z j ε M, G.BoundedTrials t b C m ε

lemma ThreePieces.polynomial_tests (h : R.ThreePieces E F Z) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hb : R.BoundedLikelihoods E Z j t b) :
    R.PolynomialTests E j t b := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨C,?_⟩
  intro m ε he
  let M : Level R.Row := ⟨Unit,fun _ _ => ()⟩
  obtain ⟨G⟩ := h.mixed_hierarchy j he M
  exact G.polynomial_test ht he le_rfl (hC m ε he M G)

theorem ThreePieces.tilts_of_bounded (h : R.ThreePieces E F Z)
    (hb : ∀ j (r : Ramsey.Ratio),
      R.BoundedLikelihoods E Z j r.val (Regular.cost (R.limitingDen j) r.val)) :
    R.Tilts (R.regularScore E) :=
  tilts_of_projections fun j r => (h.polynomial_tests (ratio_bounds r) (hb j r)).project

end Subthree.Run
