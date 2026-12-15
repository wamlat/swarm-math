import Subthree.RunLikelihoodParameters

/-! Uniform weighted comparison for every fixed polynomial test and hence all powers of the truncation. -/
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

theorem MixedHierarchy.scalar_transfer (k : ℕ) (hf : Poly f) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      ∀ w : (G.levels l).Label → R.Row i → ℝ, (∀ a v, |w a v| ≤ 1) →
        scalarLoss (G.nested hkl) B f w < ε := by
  obtain ⟨A,_,ds,c,hc,hf⟩ := hf
  obtain ⟨b,hb,ht⟩ := box_bound (2*(2/R.c)) hc
  filter_upwards [G.weighted_polynomial k ds hb he] with l hl
  intro hkl
  filter_upwards [hl hkl] with i hi B w hw
  have hu := hi B w (fun d a v => c d (cellParameters (G.nested hkl) B a v)) hw
    (fun d a v => ht d _ (cell_box (G.nested hkl) B a v))
  unfold scalarLoss scalarValue normalValue
  simp only [hf]
  exact hu

theorem MixedHierarchy.likelihood_powers (k m p : ℕ) (t : ℝ) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ hkl : k ≤ l, ∀ᶠ i in U, ∀ B : G.Charts l i,
      ∀ w : (G.levels l).Label → R.Row i → ℝ, (∀ a v, |w a v| ≤ 1) →
        scalarLoss (G.nested hkl) B (fun s τ u => (truncation s τ u t m)^p) w < ε :=
  G.scalar_transfer k ((Poly.truncated t m).pow p) he

end Subthree.Run
