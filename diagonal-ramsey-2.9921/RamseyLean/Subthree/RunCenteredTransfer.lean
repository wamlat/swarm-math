import Subthree.RunCenteredTerms

/-! Weighted transfer for products of centered measurements times homogeneous monomials. -/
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
variable {d p q : ℕ}
open FactorTerm

theorem MixedHierarchy.centered_transfer (k : ℕ) (ds : List ℕ) (fs : List FactorTerm)
    (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i, ∀ w L,
      (∀ a v, |w a v| ≤ 1) → (∀ a, B.Matches a (L a)) →
      B.weightedError (R.columnWeights j i) w L (distribution (G.nested hkl) B ds fs) < ε := by
  induction ds generalizing fs ε with
  | nil =>
    simp only [distribution_nil]
    exact G.homogeneous_transfer k fs he
  | cons d ds ih =>
    cases d with
    | zero =>
      simp only [distribution_zero]
      exact ih _ he
    | succ d =>
      filter_upwards [ih (square d :: fs) (half_pos he),ih (trace d :: fs) (half_pos he)]
        with l hu hv
      intro hkl
      filter_upwards [hu hkl,hv hkl] with i hi hj B w L hw hL
      rw [distribution_succ]
      exact (B.weighted_sub _ _ _ _ _).trans_lt
        ((add_lt_add (hi B w L hw hL) (hj B w L hw hL)).trans_eq (add_halves _))

end Subthree.Run
