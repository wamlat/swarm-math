import Subthree.SignalRectangle

/-! The overlap is a Gram entry of the original column vectors. Its fourth moment stays bounded. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}
open ProbabilityTheory Compare
variable {d : JointSample R}
open Frob.Prefix
variable {D : Series R.rowWeights R.pwr} {V : Paths d.Ω}
open Labels
variable {A : ℕ → Type} [∀ i, Fintype (A i)] {T S : Lists R.Row A R.pwr}
  {b : Bool → Prefix.Space → ℝ} {j : Bool}

def rawSide (R : Run P) : Side R.rowWeights R.Col Bool where
  X i w j := R.graphVector j i w
  moments := R.graph_moments

theorem raw_single (R : Run P) (j : Bool) :
    ∀ᶠ i in U, single R.rawSide R.rawSide j i = flatten (R.overlapScore j) i := by
  filter_upwards [R.matrix_input j] with i hi
  funext w
  change Tensor.kernel (R.graphVector j i) w.1 w.2 = _
  rw [graphVector,Residual.raw_gram _ _ (hi.power.trans_le hi.low).le]
  rfl

lemma overlap_fourth (R : Run P) (j : Bool) :
    Square (draws R.rowWeights) (fun i w => flatten (R.overlapScore j) i w ^ 2) := by
  apply (mixed_square R.rawSide R.rawSide R.rawSide R.rawSide j j).congr
  filter_upwards [R.raw_single j] with i hi
  simp only [hi,sq]

lemma JointSample.total_observed (d : JointSample R) (E Z : Projector R.Row)
    (hb : ∀ j, Measurable (b j)) (j : Bool) :
    Observed R.rowWeights (d.sample E Z) (flatten (R.overlapScore j)) ((d.model hb).totalScore j) :=
  ⟨((d.model hb).regMeas j).add ((d.model hb).resMeas j),(d.matches E Z hb).total j⟩

end Subthree.Run
