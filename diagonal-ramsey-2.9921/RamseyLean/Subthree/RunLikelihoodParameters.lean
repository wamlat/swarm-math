import Subthree.LikelihoodTraceBounds

/-! Evaluate a single scalar test at a cell-column pair in both row and standard normal coordinates. -/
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

def cellParameters (a : H.Label) (v : R.Col i) :=
  parameters (‖linBlock h B a v‖^2) (powerTrace (quadMatrix h B a v))

lemma cell_box (a : H.Label) (v : R.Col i) :
    cellParameters h B a v ∈ boxSet (2*(2/R.c)) := by
  have hh := block_sizes h B a v
  have hc : 0 < 2/R.c := by have := R.hc; positivity
  exact in_box (hh.1.trans (by linarith)) hh.2

def scalarValue (f : ScalarTest) (a : H.Label) (v : R.Col i) (u : R.TrialSpace i) :=
  f (‖linBlock h B a v‖^2) (powerTrace (quadMatrix h B a v)) (measured h B a v u)

def normalValue (f : ScalarTest) (a : H.Label) (v : R.Col i)
    (u : R.quadIndex i ⊕ R.Row i → ℝ) :=
  f (‖linBlock h B a v‖^2) (powerTrace (quadMatrix h B a v)) (gaussianMeasurement h B a v u)

def scalarLoss (f : ScalarTest) (w : H.Label → R.Row i → ℝ) :=
  B.loss (R.columnWeights j i) w (scalarValue h B f)
    (fun a v => ∫ u, normalValue h B f a v u ∂Frame.stdLaw (R.quadIndex i ⊕ R.Row i))

lemma normal_integrable (hf : Poly f) (a : H.Label) (v : R.Col i) :
    Integrable (normalValue h B f a v) (Frame.stdLaw (R.quadIndex i ⊕ R.Row i)) := by
  obtain ⟨A,_,ds,c,_,he⟩ := hf
  unfold normalValue
  simp only [he]
  exact integrable_finsetSum _ fun d _ => (standard_integrable h B (ds d) a v).const_mul _

end Subthree.Run
