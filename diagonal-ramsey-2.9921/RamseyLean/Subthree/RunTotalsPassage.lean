import Subthree.LoebEventDifference

/-! Reduce graph approximation of the limiting integrals to the same question at each fixed threshold. -/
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

def CountChoice.report (C : CountChoice R E) (J : JumpData d E Z)
    (j : Bool) (t M : ℝ) (q m : ℕ) (A : Set (Point (Pair R.Row)))
    (B : Set (Fin k → Prefix.Space)) (z : Reading) :=
  ∫ x in A, C.totals J j t M q m B z x ∂pairLaw R.rowWeights

def JumpData.report (J : JumpData d E Z)
    (j : Bool) (t M : ℝ) (q : ℕ) (A : Set (Point (Pair R.Row)))
    (B : Set (Fin k → Prefix.Space)) (z : Reading) :=
  ∫ x in A, J.exactTotal j t M q B z x ∂pairLaw R.rowWeights

theorem CountChoice.GraphJumps.report_limit (h : C.GraphJumps J) (hs : R.ThreePieces E F Z)
    (j : Bool) (ht : t ∈ Set.Icc (0:ℝ) 1) (hm : 1 ≤ M) (q : ℕ) (hb : MeasurableSet B)
    (ha : ∀ m, R.Achieves (R.regularScore E) j t M (C.report J j t M q m A B)) :
    R.Achieves (R.regularScore E) j t M (J.report j t M q A B) ∧
      ∀ z, Integrable (J.exactTotal j t M q B z) (pairLaw R.rowWeights) := by
  have hp (ε : ℝ) (he : 0 < ε) : ∃ m, ∀ z : Reading,
      Integrable (J.exactTotal j t M q B z) (pairLaw R.rowWeights) ∧
      |C.report J j t M q m A B z - J.report j t M q A B z| ≤ ε := by
    obtain ⟨m,hi,hb'⟩ := (h.total_small hs j hm q k he).exists
    refine ⟨m,fun z => ?_⟩
    have hu := event_difference (h.totals_int j ht hm q m hb z)
      (J.exact_meas j t M q hb z) hi (C.total_error J j ht hm q m B z)
    exact ⟨hu.1,(hu.2 A).trans hb'⟩
  refine ⟨Achieves.closed fun ε he => ?_,fun z => ((hp 1 one_pos).choose_spec z).1⟩
  obtain ⟨m,hz⟩ := hp ε he
  exact ⟨_,ha m,fun z => (hz z).2⟩

end Subthree.Run
