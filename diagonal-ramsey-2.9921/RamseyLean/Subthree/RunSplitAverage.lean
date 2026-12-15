import Subthree.RunSplitSquare

/-! The conditional averages on any fixed graph event converge to the integrals of the recorded totals. -/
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
variable {C : CountChoice R E} {J : JumpData d E Z}
variable {q k : ℕ} {j : Bool} {M t : ℝ} {B : Set (Fin k → Prefix.Space)}
variable {A : Set (Point (Pair R.Row))}
variable {r : ℕ} {h : q ≤ r} {T : Set (Fin k → Mark r)} {z : Reading}

abbrev AllReadings (R : Run P) := Reading → ∀ i, Pair R.Row i → ℝ

def averageOn (R : Run P) (H : Event (Pair R.Row)) (X : R.AllReadings) (i : ℕ)
    (z : Reading) := (Loeb.draws R.rowWeights i).mean (Loeb.masked H (X z) i)

theorem CountChoice.GraphJumps.split_average (a : C.GraphJumps J) (j : Bool)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hm : 1 ≤ M) (h : q ≤ r) (m : ℕ)
    (T : Set (Fin k → Mark r)) (H : Event (Pair R.Row)) (z : Reading) :
    Tendsto (fun i => R.averageOn H (C.orderedSplit j t M h m T) i z) U
      (𝓝 (C.report J j t M q m (Loeb.lift H) ((heads r) ⁻¹' T) z)) :=
  (a.split_limit j t M h m T z).on_event (C.split_square j ht hm h m T z) H

end Subthree.Run
