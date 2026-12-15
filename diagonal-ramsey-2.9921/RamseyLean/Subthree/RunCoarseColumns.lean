import Subthree.RunCoarseRadius

/-! One bounded coefficient vector per fine cell and graph column, calculated from raw responses on the ancestor. -/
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
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)

def coeffColumn (a : H.Label) (v : R.Col i) :=
  B.fittedCoeff (R.normalized j i) ((finiteSplit R.rowWeights D i).part (parent h a))
    (coeffRadius D (parent h a)) a v

def targetColumn (a : H.Label) (v : R.Col i) := B.target (R.normalized j i) a v

def columnLoss (a : H.Label) := (R.columnWeights j i).mean fun v =>
  ‖coeffColumn h B a v - targetColumn B a v‖^2

def stepLoss (a : H.Label) :=
  (R.columnWeights j i).mean fun v =>
    ‖B.packed (R.normalized j i) ((finiteSplit R.rowWeights D i).part (parent h a)) a v -
      B.packed (R.normalized j i) ((finiteSplit R.rowWeights H i).part a) a v‖^2

lemma coeffColumn_bound (a : H.Label) (v : R.Col i) :
    ‖coeffColumn h B a v‖ ≤ 2/R.c :=
  (shrink_le (coeffRadius_bounds D (parent h a)).1 _).trans (coeffRadius_bounds _ _).2

lemma columnLoss_nn (a : H.Label) : 0 ≤ columnLoss h B a :=
  (R.columnWeights j i).mean_nonneg fun _ => sq_nonneg _

lemma columnLoss_le (hb : ∀ w v, |R.normalized j i w v| ≤ 2/R.c) (a : H.Label) :
    columnLoss h B a ≤ (2/R.c+2/R.c)^2 := by
  have hc := R.hc
  apply Weights.mean_le
  intro v
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add (coeffColumn_bound h B a v) (B.target_bound _ _ _ hb (by positivity)))) _

end Subthree.Run
