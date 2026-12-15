import Subthree.RunReferenceTests

/-! Apply comparisons at the three required scales to pass from a reference bound to a trial bound. -/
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

def Compares (t : ℝ) (n : ℕ) (φ : ℝ → ℝ) (ε : ℝ) :=
  ∀ w : R.Row i → ℝ, (∀ x, w x ∈ Set.Icc (0:ℝ) 1) →
    trialAverage j w (likelihoodTrial h B t n) φ - referenceAverage h B t n φ w ≤ ε

variable {h B} {n : ℕ}

lemma Compares.test (hc : Compares h B t n φ ε) (b : ℝ)
    (w : R.Row i → ℝ) (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) :
    trialAverage j w (likelihoodTrial h B t n) φ - (R.rowWeights i).mean w*b ≤
      ε + referenceExcess h B t n φ b := by
  have hh := add_le_add (hc w hw) (reference_excess_le h B t n φ b w hw)
  rwa [sub_add_sub_cancel] at hh

lemma Compares.one (hc : Compares h B t n φ ε) (b : ℝ) :
    trialAverage j (fun _ => 1) (likelihoodTrial h B t n) φ - b ≤
      ε + referenceExcess h B t n φ b := by
  simpa only [Weights.mean_const,one_mul] using hc.test b (fun _ => 1) (by simp)

lemma ReferenceBounds.bounded (hr : ReferenceBounds h B t b C m n ε N D')
    (hp : ∀ p ≤ m, Compares h B t n (fun z => (clipped N z)^(2*p)) 1)
    (hl : Compares h B t n (cappedError N D') (ε/16))
    (hc : Compares h B t n (fun z => Ent.xlog (clipped N z)) (ε/2)) :
    TrialBounds j b (fun p => C p+2) m ε N D' (likelihoodTrial h B t n) := by
  refine ⟨fun p hm => ?_,?_,fun w hw => ?_⟩
  · linarith only [(hp p hm).one (C p),hr.powers p hm]
  · linarith only [hl.one 0,hr.loss]
  exact (hc.test b w hw).trans ((add_le_add le_rfl hr.prices).trans_eq (add_halves _))

end Subthree.Run
