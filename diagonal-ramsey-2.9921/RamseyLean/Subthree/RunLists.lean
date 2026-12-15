import Subthree.ListTransport

/-! The same row space and list family work for both colours of a
graph run. The column spaces use the respective column weights. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

abbrev Row (i : ℕ) := Subtype (R.x i).retained
abbrev Col (i : ℕ) := (R.x i).V
abbrev pwr (i : ℕ) := (R.x i).K.n
abbrev slotIndex := Padded.Slots R.pwr

def rowWeights (i : ℕ) : Weights (R.Row i) := (R.x i).law
def columnWeights (j : Bool) (i : ℕ) : Weights (R.Col i) := (R.x i).columnLaw j

lemma pwr_limit : Tendsto R.pwr U atTop := R.power_grows.mono_left Nat.hyperfilter_le_atTop

theorem matrix_input (j : Bool) :
    ∀ᶠ i in U, Weighted.Input (R.rowWeights i) (R.columnWeights j i) ((R.x i).entries j)
      (R.pwr i) ((R.x i).factor j) (s.price j) R.δ R.c :=
  large (R.inputs.mono fun _ hi => hi j)

def matrixFactor (j : Bool) : Multiplier R.Row R.Col := Padded.factor (R.matrix_input j)

def listRows := Padded.family R.rowWeights R.slotIndex R.pwr
def listColumns (j : Bool) := Padded.family (R.columnWeights j) R.slotIndex R.pwr

theorem row_admissible : Generator.Admissible R.listRows :=
  Padded.cubic_admissible R.pwr_limit

theorem column_admissible (j : Bool) : Generator.Admissible (R.listColumns j) :=
  Padded.cubic_admissible R.pwr_limit

theorem list_transport (j : Bool) :
    (R.matrixFactor j).Transport (Support.span R.listRows) (Support.span (R.listColumns j)) :=
  Padded.factor_transport R.pwr_limit (R.matrix_input j)

end Subthree.Run
