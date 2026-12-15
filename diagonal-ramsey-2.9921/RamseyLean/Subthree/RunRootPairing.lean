import Subthree.PrefixOutsideLimit

/-! The rooted prediction identity for every pair of positions, with arbitrary row restrictions on the first one. -/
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

theorem root_pairing (B : Prefix.Input R.rowWeights R.pwr) : RootPairing B := by
  intro q t h u J hj p r
  have ht := outside_limit B R.pwr_limit h u p r J hj
  apply ht.congr'
  refine Eventually.of_forall fun i => ?_
  have he (l : Pos B q i) (w v : R.Row i) :
      Prefix.outside B h u i l w v - J.left.forecastKernel J.right J.part J.part i w v =
        outsideTerm B h u J i l w v := by
    rw [outside_eq,hj,outsideTerm,CountTerm.raw,atMark,sub_right_comm]
  simp only [he]
  rfl

theorem ThreePieces.local_loss (hs : R.ThreePieces E F Z) (C : CountChoice R E) : C.LocalLoss :=
  hs.loss_of_pairing C (root_pairing C.lists)

end Subthree.Run
