import Subthree.RunHitRows

/-! A single prediction identity for sublists suffices for all bounded tests of one root and any one count term. -/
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

def RootPairing (B : Prefix.Input R.rowWeights R.pwr) :=
  ∀ {q t : ℕ} (h : q ≤ t) (u : Fin (t+1)) (J : CountTerm R.rowWeights R.pwr),
    B u.val = J.data → R.RowTests (lists B q true) (lists B q false) (outsideTerm B h u J)

theorem RootPairing.null (hr : RootPairing B) (h : q ≤ t) (u : Fin (t+1))
    (J : CountTerm R.rowWeights R.pwr) (hj : B u.val = J.data) :
    R.NullHits (lists B q true) (lists B q false) (outsideTerm B h u J) :=
  NullHits.of_weak (hr h u J hj).weak (hit_outside B h u J)

end Subthree.Run
