import Subthree.WickLikelihoodSum

/-! The graph likelihood polynomial splits into the constant, the linear projection approximation, and the higher terms. -/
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

def likelihoodRow (t : ℝ) (m : ℕ) (a : H.Label) (w : R.Row i) (v : R.Col i) :=
  truncation (‖linBlock h B a v‖^2) (powerTrace (quadMatrix h B a v))
    (measured h B a v (B.normalized a w)) t m

def likelihoodTrial (t : ℝ) (m : ℕ) (w : R.Row i) (v : R.Col i) :=
  likelihoodRow h B t m (H.tag i w) w v

def higherWeight (t : ℝ) (d : Chaos.Label) :=
  t^(d.1+2) * wickFactor d.2 (d.1+2-d.2)

def higherWick (d : Chaos.Label) := wickTerm h B d.2 (d.1+2-d.2)

lemma likelihood_decomposition (t : ℝ) (m : ℕ) :
    likelihoodTrial h B t (m+1) = fun w v =>
      1 + t * linearPolynomial h B w v +
        ∑ d ∈ higher m, higherWeight t d * higherWick h B d w v := by
  funext w v
  rw [likelihoodTrial,likelihoodRow,truncation_split,← measured_first]
  congr 1
  apply sum_congr rfl
  intro d _
  rw [higherWeight,higherWick,mul_assoc,rowCoeff_wick]
  rfl

end Subthree.Run
