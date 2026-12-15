import Subthree.RunCoarsePairLevel

/-! Separate the two blocks of each bounded coefficient. Both blocks use a single radial multiplier. -/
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

def coeffWeight (a : H.Label) (v : R.Col i) :=
  if 0 < prob R.rowWeights (D.event (parent h a)) then
    shrink (2/R.c) (B.packed (R.normalized j i)
      ((finiteSplit R.rowWeights D i).part (parent h a)) a v) else 0

def linBlock (a : H.Label) (v : R.Col i) :=
  coeffWeight h B a v • B.linCoeff (R.normalized j i)
    ((finiteSplit R.rowWeights D i).part (parent h a)) a v

def quadBlock (a : H.Label) (v : R.Col i) :=
  coeffWeight h B a v • B.quadCoeff (R.normalized j i)
    ((finiteSplit R.rowWeights D i).part (parent h a)) a v

lemma coeffWeight_mem (a : H.Label) (v : R.Col i) :
    coeffWeight h B a v ∈ Set.Icc (0:ℝ) 1 := by
  have hc := R.hc
  unfold coeffWeight
  split
  · exact shrink_mem (by positivity) _
  exact ⟨le_rfl,zero_le_one⟩

lemma coeff_blocks (a : H.Label) (v : R.Col i) :
    coeffColumn h B a v = packCoeff (linBlock h B a v) (quadBlock h B a v) := by
  rw [linBlock,quadBlock,pack_smul,coeffColumn,Coordinates.fittedCoeff,
    coeffWeight,coeffRadius]
  split
  · rfl
  rw [zero_smul]
  exact norm_le_zero_iff.mp (shrink_le le_rfl _)

end Subthree.Run
