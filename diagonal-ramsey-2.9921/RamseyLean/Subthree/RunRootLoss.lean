import Subthree.RunAwayTerms

/-! Reduction of local loss identification to the two-position identity for sublists. -/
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
variable {a b : ∀ i, A i → Finset (R.Col i)}
  {K : ∀ i, A i → R.Row i → R.Row i → ℝ}
variable {X Y : ℕ → R.Positions A} {H : R.Positions A}
variable {B : Prefix.Input R.rowWeights R.pwr} {q t : ℕ}
variable (C : CountChoice R E)

theorem ThreePieces.root_estimate (hs : R.ThreePieces E F Z) (hr : RootPairing C.lists) :
    C.RootEstimate := by
  intro q m j H hh
  exact ((hs.regular_null rfl rfl j).add (C.away_null hr q m j)) H hh

theorem ThreePieces.loss_of_pairing (hs : R.ThreePieces E F Z) (hr : RootPairing C.lists) :
    C.LocalLoss :=
  C.local_loss (hs.root_estimate C hr)

end Subthree.Run
