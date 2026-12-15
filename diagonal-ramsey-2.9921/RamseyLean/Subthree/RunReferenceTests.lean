import Subthree.RunReferenceDifference

/-! Separate the comparison of bounded tests from the moment, clipping and entropy estimates on the Gaussian side. -/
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
variable {v : R.Row i → R.Col i → ℝ} {N D' : ℝ} {φ : ℝ → ℝ}
open Regular.Frame

def MixedHierarchy.Comparison :=
  ∀ k n : ℕ, ∀ t : ℝ, ∀ φ : ℝ → ℝ, BoundedTest φ → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      ∀ w : R.Row i → ℝ, (∀ x, w x ∈ Set.Icc (0:ℝ) 1) →
        trialAverage j w (likelihoodTrial (G.nested hkl) B t n) φ -
          referenceAverage (G.nested hkl) B t n φ w ≤ ε

structure ReferenceBounds (t b : ℝ) (C : ℕ → ℝ) (m n : ℕ) (ε N L : ℝ) : Prop where
  powers : ∀ p ≤ m, referenceExcess h B t n (fun z => (clipped N z)^(2*p)) (C p) ≤ 1
  loss : referenceExcess h B t n (cappedError N L) 0 ≤ ε/16
  prices : referenceExcess h B t n (fun z => Ent.xlog (clipped N z)) b ≤ ε/2

def MixedHierarchy.ReferenceTrials (t b : ℝ) (C : ℕ → ℝ) (m : ℕ) (ε : ℝ) :=
  ∃ N : ℝ, 0 ≤ N ∧ ∃ n : ℕ, ∀ L : ℝ, 0 < L →
    ∀ᶠ k in atTop, ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      ReferenceBounds (G.nested hkl) B t b C m (n+1) ε N L

end Subthree.Run
